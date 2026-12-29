// Generates disjoint-switch certificates. Only the decoder validates the final proof.
#define main replay_is_not_used
#include "../decode.cpp"
#undef main
#include <ctime>

#include <unordered_map>
#include <ctime>
#include <numeric>
using namespace std;
struct Code{
    mask_t x=0,y=0;
    uint64_t wins=0;
};
vector<Code> tables[5];
uint64_t total[5];
void prepare(){
 for(int m=2;m<=4;++m){
    int perm[4]={0,1,2,3};
    int j=0;
    do{
        int q=0;
        for(mask_t x=1;x<bit(m-1);++x){
            mask_t y=0;
            for(mask_t b=x;b;b&=b-1)y|=bit(perm[first(b)]);
            if(!j)for(mask_t z=1;z<bit(m);++z)if(pop(x)==pop(z))tables[m].push_back({x,z,0});
            for(;tables[m][q].x==x;++q){
                if(tables[m][q].y==y)tables[m][q].wins|=uint64_t(1)<<j;
                if(q+1==int(tables[m].size())){++q;break;}
            }
        }
        ++j;
    }while(next_permutation(perm,perm+m));
    total[m]=(uint64_t(1)<<j)-1;
    for(int k=0;k<j;k++){
        int c=0;
        for(auto opt:tables[m])c+=(opt.wins>>k)&1;
        demand(c==int(bit(m-1))-1,"wrong table");
    }
 }
}
uint64_t sig(const Mat& a){
    uint64_t h=0;
    for(int i=0;i<n;++i)h=0x9e3779b97f4a7c15ull*h+a[i];
    return h;
}
struct Info{
    int failed=0;
    int success=0;
    bool visiting=false;
};
struct Option{
    Mat next;
    uint64_t wins;
};
struct Attempt{
    mask_t pair;
    uint64_t left;
    int cost;
    vector<Option> cand;
};
struct Strategy{
    Target goal;
    int copies;
    int nodes=0,limit;
    long long leaves=0;
    unordered_map<uint64_t,Info> data;
    vector<pair<Mat,mask_t>> path;
    Strategy(Mat root,int limit):goal(root,n),copies(count(root.begin(),root.end(),root[0])),limit(limit){}
    bool endgame(const Mat& a){
        ++leaves;
        bool test=copies<=1;
        if(!test)for(int i=copies-1;i<n;++i)if(a[i]==a[i-copies+1]){test=true;break;}
        if(test&&goal.larger(a))return true;
        return Symmetry(a).check();
    }
    bool solve(const Mat& a,int depth,bool openCase=false){
        auto& info=data[sig(a)];
        if(info.success)return true;
        if(info.failed>=depth||info.visiting||nodes>=limit)return false;
        ++nodes;
        info.visiting=true;
        auto good=[&](mask_t f){
            path.emplace_back(a,f);
            info.visiting=false;
            info.success=f;
            return true;
        };
        Mat cols{};
        for(int i=0;i<n;++i)for(auto r=a[i];r;r&=r-1)cols[first(r)]|=bit(i);
        vector<Attempt> follow;
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            mask_t xx=cols[i]&~cols[j], yy=cols[j]&~cols[i];
            int m=pop(xx);
            if(m<2||m>4)continue;
            int x[4],y[4];
            for(int z=0;z<m;++z){
                x[z]=first(xx);xx&=xx-1;
                y[z]=first(yy);yy&=yy-1;
            }
            Attempt pending{bit(i)|bit(j),total[m],0,{}};
            uint64_t tested=0;
            while(pending.left){
                auto one=pending.left&-pending.left;
                bool won=false;
                int u=-1;
                for(auto& q:tables[m]){
                    ++u;
                    if(!(q.wins&one)||((tested>>u)&1))continue;
                    tested|=uint64_t(1)<<u;
                    Mat b=a;
                    for(auto r=q.x;r;r&=r-1)b[x[first(r)]]^=pending.pair;
                    for(auto r=q.y;r;r&=r-1)b[y[first(r)]]^=pending.pair;
                    for(int t=1;t<n;++t){
                        mask_t v=b[t];int k=t;
                        while(k&&b[k-1]<v){b[k]=b[k-1];--k;}
                        b[k]=v;
                    }
                    if(endgame(b)){
                        pending.left&=~q.wins;won=true;break;
                    }
                    if(depth>1)pending.cand.push_back({b,q.wins});
                }
                if(!won)break;
            }
            if(!pending.left)return good(pending.pair);
            if(depth<=1)continue;
            int u=-1;
            for(auto& q:tables[m]){
                ++u;
                if(!(q.wins&pending.left)||((tested>>u)&1))continue;
                Mat b=a;
                for(auto r=q.x;r;r&=r-1)b[x[first(r)]]^=pending.pair;
                for(auto r=q.y;r;r&=r-1)b[y[first(r)]]^=pending.pair;
                sort(b.begin(),b.begin()+n,greater<mask_t>());
                if(endgame(b))pending.left&=~q.wins;
                else pending.cand.push_back({b,q.wins});
            }
            if(!pending.left)return good(pending.pair);
            pending.cost=__builtin_popcountll(pending.left)*100/__builtin_popcountll(total[m])+m;
            follow.push_back(move(pending));
        }
        sort(follow.begin(),follow.end(),[](auto& l,auto&r){return l.cost<r.cost;});
        for(auto& op:follow){
            while(op.left){
                auto one=op.left&-op.left;
                bool won=false;
                for(auto& x:op.cand)if(x.wins&one){
                    if(solve(x.next,depth-1)){
                        op.left&=~x.wins;
                        won=true;
                        break;
                    }
                }
                if(!won)break;
            }
            if(!op.left)return good(op.pair);
            if(nodes>=limit)break;
        }
        info.visiting=false;
        info.failed=depth;
        return false;
    }
};

struct Cut {mask_t rows,cover;};
struct Variable{mask_t pair,domain;vector<Cut> options;};
struct Csp{
    const Mat& a;
    Target goal;
    int copies;
    vector<Variable> vars;
    mask_t rel[120][120][24];
    vector<vector<mask_t>> witness;
    struct Clause { int i,j,k; mask_t x,y,z; };
    vector<Clause> extra;
    vector<mask_t> chosen;
    int attempts=0;
    Strategy prior;
    uint64_t count=0;
    int nodes=0;
    Csp(const Mat& a):a(a),goal(a,n),copies(std::count(a.begin(),a.end(),a[0])),prior(a,10000000){}
    inline bool terminal(const Mat& b){
        count++;
        bool possible=copies==1;
        if(!possible)for(int i=0;i<n;++i){
            int k=0;
            for(int j=i;j<n;++j)k+=b[i]==b[j];
            if(k>=copies){possible=true;break;}
        }
        if(possible&&goal.larger(b))return true;
        return Symmetry(b).check();
    }
    void toggle(Mat& b,mask_t rows,mask_t pair){
        for(;rows;rows&=rows-1)b[first(rows)]^=pair;
    }
    bool build(){
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            auto pair=bit(i)|bit(j);
            mask_t X=0,Y=0;
            for(int t=0;t<n;++t){
                if((a[t]&pair)==bit(i))X|=bit(t);
                if((a[t]&pair)==bit(j))Y|=bit(t);
            }
            int m=pop(X);
            if(m<2||m>4)continue;
            mask_t y[4];
            for(int t=0;t<m;++t){y[t]=low(Y);Y^=y[t];}
            Variable v{pair,0,{}};
            int p=0;
            do{
                mask_t sub[16]={};
                v.domain|=bit(p);
                auto x=X;
                for(int z=0;z<m-1;++z){
                    for(int t=0;t<(1<<z);++t){
                        mask_t u=sub[t]|low(x)|y[z];
                        sub[t+(1<<z)]=u;
                        auto it=find_if(v.options.begin(),v.options.end(),[&](Cut c){return c.rows==u;});
                        if(it==v.options.end())v.options.push_back({u,bit(p)});
                        else it->cover|=bit(p);
                    }
                    x^=low(x);
                }
                ++p;
            }while(next_permutation(y,y+m));
            for(auto& c:v.options)if(c.cover&v.domain){
                Mat b=a;toggle(b,c.rows,pair);
                if(terminal(b)){v.domain&=~c.cover;witness.push_back({pair,c.rows});}
            }
            if(!v.domain)return false;
            vars.push_back(v);
        }
        sort(vars.begin(),vars.end(),[](auto&v,auto&w){return pop(v.domain)<pop(w.domain);});
        int t=vars.size();
        for(int i=0;i<t;++i)for(int j=0;j<t;++j)
            for(int p=0;p<24;++p)rel[i][j][p]=vars[j].domain;
        for(int i=0;i<t;++i)for(int j=i+1;j<t;++j){
            auto& v=vars[i]; auto& w=vars[j];
            if(v.pair&w.pair)continue;
            for(auto c:v.options)if(c.cover&v.domain){
                Mat b=a;toggle(b,c.rows,v.pair);
                for(auto e:w.options)if(e.cover&w.domain){
                    bool useful=false;
                    for(auto x=c.cover&v.domain;x;x&=x-1)
                        if(rel[i][j][first(x)]&e.cover&w.domain){useful=true;break;}
                    if(!useful)continue;
                    Mat q=b;toggle(q,e.rows,w.pair);
                    if(terminal(q)){
                        witness.push_back({v.pair,c.rows,w.pair,e.rows});
                        for(auto x=c.cover&v.domain;x;x&=x-1)rel[i][j][first(x)]&=~e.cover;
                        for(auto y=e.cover&w.domain;y;y&=y-1)rel[j][i][first(y)]&=~c.cover;
                    }
                }
            }
            for(auto x=v.domain;x;x&=x-1)if(!(rel[i][j][first(x)]&w.domain))v.domain^=low(x);
            for(auto y=w.domain;y;y&=y-1)if(!(rel[j][i][first(y)]&v.domain))w.domain^=low(y);
            if(!v.domain||!w.domain)return false;
        }
        return true;
    }
    bool possible(vector<mask_t> dom){
        int t=vars.size();
        for(bool any=true;any;){
            any=false;
            for(auto& c:extra){
                int ids[]={c.i,c.j,c.k}; mask_t ban[]={c.x,c.y,c.z};
                int omit=-1;
                for(int h=0;h<3;++h)if(dom[ids[h]]&~ban[h]){
                    if(omit>=0){omit=-2;break;}
                    omit=h;
                }
                if(omit==-1)return false;
                if(omit>=0&&(dom[ids[omit]]&ban[omit])){
                    dom[ids[omit]]&=~ban[omit];any=true;
                }
            }
            for(int i=0;i<t;++i){
                for(auto x=dom[i];x;x&=x-1){
                    bool ok=true;
                    for(int j=0;j<t;++j)if(!(rel[i][j][first(x)]&dom[j])){ok=false;break;}
                    if(!ok){dom[i]^=low(x);any=true;}
                }
                if(!dom[i])return false;
            }
        }
        int k=-1,best=0;
        if(++nodes >= 1000)return true; // abstain, never assert UNSAT
        for(int i=0;i<t;++i)if(pop(dom[i])>1){
            int activity=0;
            for(auto x=dom[i];x;x&=x-1)
                for(int j=0;j<t;++j)
                    if(dom[j]&~rel[i][j][first(x)])activity+=1024*pop(dom[j]&~rel[i][j][first(x)])/pop(dom[j]);
            activity/=pop(dom[i])*pop(dom[i]);
            if(activity>best){best=activity;k=i;}
        }
        if(k<0)for(auto&c:extra){
            int ids[]={c.i,c.j,c.k}; mask_t ban[]={c.x,c.y,c.z};
            if((dom[c.i]&c.x)&&(dom[c.j]&c.y)&&(dom[c.k]&c.z)){
                for(int h=0;h<3;++h)if(pop(dom[ids[h]])>1){k=ids[h];break;}
                if(k>=0)break;
            }
        }
        if(k<0){chosen.clear();for(auto v:dom)chosen.push_back(low(v));return true;}
        for(auto x=dom[k];x;x&=x-1){
            auto next=dom;
            next[k]=low(x);
            if(possible(next))return true;
        }
        return false;
    }
    bool excluded(){
        if(!build())return true;
        vector<mask_t> dom;
        for(auto&v:vars)dom.push_back(v.domain);
        for(attempts=0;attempts<4;++attempts){
            nodes=0;
            if(!possible(dom))return true;
            if(nodes>=1000)return false;
            if(!advance(dom))return false;
        }
        return false;
    }
    bool advance(vector<mask_t>& dom){
        if(prior.nodes>16)return false;
        int t=vars.size();
        for(int i=0;i<t;++i){
            auto&v=vars[i];
            for(auto x:v.options)if(x.cover&chosen[i]){
                Mat b=a;
                toggle(b,x.rows,v.pair);
                sort(b.begin(),b.begin()+n,greater<mask_t>());
                if(prior.nodes>16)return false;
                if(prior.solve(b,1)){
                    witness.push_back({v.pair,x.rows});
                    dom[i]&=~x.cover;
                    return true;
                }
            }
        }
        for(int i=0;i<t;++i)for(int j=i+1;j<t;++j){
            auto& v=vars[i];auto& w=vars[j];
            if(v.pair&w.pair)continue;
            for(auto x:v.options)if(x.cover&chosen[i])
            for(auto y:w.options)if(y.cover&chosen[j]){
                Mat b=a;
                toggle(b,x.rows,v.pair);toggle(b,y.rows,w.pair);
                sort(b.begin(),b.begin()+n,greater<mask_t>());
                if(prior.nodes>16)return false;
                if(prior.solve(b,1)){
                    witness.push_back({v.pair,x.rows,w.pair,y.rows});
                    for(auto r=x.cover;r;r&=r-1)rel[i][j][first(r)]&=~y.cover;
                    for(auto r=y.cover;r;r&=r-1)rel[j][i][first(r)]&=~x.cover;
                    return true;
                }
            }
        }
        return false;
    }
};
int main(int argc,char** argv){
    if(argc!=3||stoi(argv[1])!=13||stoi(argv[2])!=4)return 2;
    n=stoi(argv[1]);d=stoi(argv[2]);all=bit(n)-1;prepare();
    Mat a{};
    int t=0,solved=0;
    uint64_t work=0;
    while(cin>>a[0]){
        for(int i=1;i<n;++i)cin>>a[i];
        Csp game(a);bool r=game.excluded();
        work+=game.count;t++;solved+=r;
        for(int i=0;i<n;++i)cout<<a[i]<<" ";
        cout<<(r?1+int(game.prior.path.size()):-1)<<"\n";
        if(r){
            for(auto& step:game.prior.path){
                for(int i=0;i<n;++i)cout<<step.first[i]<<" ";
                cout<<step.second<<"\n";
            }
            for(int i=0;i<n;++i)cout<<a[i]<<" ";
            cout<<-int(game.witness.size())<<"\n";
            for(auto& clause:game.witness){
                for(auto x:clause)cout<<x<<" ";
                cout<<"\n";
            }
        }
        if(!r||t%100==0||game.attempts||t<5)cerr<<t<<" rounds="<<game.attempts<<" ok="<<r<<" solved="<<solved<<" tests="<<work<<" nodes="<<game.nodes<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
