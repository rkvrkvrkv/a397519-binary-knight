// Generates disjoint-switch certificates. Only the decoder validates the final proof.
#define main replay_is_not_used
#include "../decode.cpp"
#undef main
#include <ctime>

#include <unordered_map>
#include <ctime>
#include <numeric>
using namespace std;
// A block in a printed proof contains the matrix and a list of forbidden
// joint switches. All selected column pairs have <=5 exclusive rows per
// side. Larger domains can be ignored without creating spurious proofs.
struct Block{
    Mat state;
    vector<vector<mask_t>> witness;
};
struct Search{
    const Mat& R;
    int copies;
    Target goal;
    uint64_t count=0;
    int maxDepth, childLimit, rounds, descendants=0;
    set<Mat> yes;
    set<Mat> no;
    vector<Block> proof;
    Search(const Mat& r,int depth,int limit,int rounds):R(r),copies(std::count(r.begin(),r.end(),r[0])),
          goal(r,n),maxDepth(depth),childLimit(limit),rounds(rounds){}
    bool solve(const Mat&,int);
};
using Choices=unsigned __int128;
inline int first(Choices a){
    auto b=uint64_t(a);
    return b?__builtin_ctzll(b):64+__builtin_ctzll(uint64_t(a>>64));
}
inline int pop(Choices a){return __builtin_popcountll(uint64_t(a))+__builtin_popcountll(uint64_t(a>>64));}
inline Choices low(Choices a){return a&-a;}
struct Template{mask_t x,y;Choices cover;};
vector<Template> repertoire[6];
Choices completeDomain[6];
void prepare(){
    for(int m=2;m<=5;++m){
        for(mask_t x=1;x<bit(m-1);++x)
        for(mask_t y=1;y<bit(m);++y)
            if(pop(x)==pop(y))repertoire[m].push_back({x,y,0});
        int perm[5]={0,1,2,3,4};
        int nr=0;
        do{
            for(auto& c:repertoire[m]){
                mask_t y=0;
                for(auto x=c.x;x;x&=x-1)y|=bit(perm[first(x)]);
                if(c.y==y)c.cover|=Choices(1)<<nr;
            }
            ++nr;
        }while(next_permutation(perm,perm+m));
        completeDomain[m]=(Choices(1)<<nr)-1;
    }
}
struct Cut {mask_t rows;Choices cover;};
struct Variable{mask_t pair;Choices domain;vector<Cut> options;int size;};
struct Csp{
    const Mat& a;
    Search& search;
    int depth;
    vector<Variable> vars;
    vector<vector<vector<Choices>>> rel;
    vector<vector<mask_t>> witness;
    struct Clause { int i,j,k; Choices x,y,z; };
    vector<Clause> extra;
    struct Quad{int idx[4];Choices ban[4];};
    vector<Quad> quads;
    vector<Choices> chosen;
    int attempts=0;

    uint64_t count=0;
    int nodes=0;
    Csp(const Mat& a,Search& s,int depth):a(a),search(s),depth(depth){}
    // For matrices with repeated initial rows, test only those choices
    // of first row whose multiplicity reaches the target multiplicity.
    bool larger_repeat(const Mat& b){
        int copies=search.copies;
        if(copies==1)return search.goal.larger(b);
        for(int i=0;i+copies<=n;++i){
            mask_t used=bit(i);
            auto x=b[i];
            for(int j=i+1;j<n;++j)if(b[j]==x)used|=bit(j);
            if(pop(used)<copies)continue;
            if(pop(used)>copies)return true;
            Target::Height h{};
            for(auto q=x;q;q&=q-1)h[first(q)]=copies;
            if(search.goal.visit(b,all^used,h,copies))return true;
        }
        return false;
    }
    // A cross-check of the row and column intersection multisets
    // rejects most nonsymmetric candidates early.
    static bool possible_symmetry(const Mat& b){
        mask_t sig[MAX_N]{},col[MAX_N]{};
        for(int i=0;i<n;++i){
            mask_t v=0;
            for(int j=0;j<i;++j){
                auto k=bit(5*pop(b[i]&b[j]));
                v+=k;sig[j]+=k;
            }
            sig[i]=v;
            for(auto x=b[i];x;x&=x-1)col[first(x)]|=bit(i);
        }
        for(int i=0;i<n;++i){
            mask_t v=0;
            for(int j=0;j<n;++j)v+=bit(5*pop(col[i]&col[j]));
            v-=bit(5*d);
            int k=0;
            while(k<n&&sig[k]!=v)++k;
            if(k==n)return false;
            sig[k]=0;
        }
        return true;
    }
    inline bool terminal(const Mat& b){
        ++count;++search.count;
        if(larger_repeat(b))return true;
        return possible_symmetry(b)&&Symmetry(b).check();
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
            if(m<2||m>search.childLimit)continue;
            mask_t x[32]={},y[32]={};
            for(int z=0;z<m;++z){
                for(int u=0;u<(1<<z);++u){
                    x[u+(1<<z)]=x[u]|low(X);
                    y[u+(1<<z)]=y[u]|low(Y);
                }
                X^=low(X);Y^=low(Y);
            }
            Variable v{pair,completeDomain[m],{},pop(completeDomain[m])};
            for(auto c:repertoire[m])v.options.push_back({x[c.x]|y[c.y],c.cover});
            for(auto& c:v.options)if(c.cover&v.domain){
                Mat b=a;toggle(b,c.rows,pair);
                if(terminal(b)){v.domain&=~c.cover;witness.push_back({pair,c.rows});}
            }
            if(!v.domain)return false;
            vars.push_back(move(v));
        }
        sort(vars.begin(),vars.end(),[](auto&v,auto&w){return pop(v.domain)<pop(w.domain);});
        int t=vars.size();
        rel.resize(t);
        for(int i=0;i<t;++i){
            rel[i].resize(t);
            for(int j=0;j<t;++j)
                rel[i][j].assign(vars[i].size,vars[j].domain);
        }
        for(int i=0;i<t;++i)for(int j=i+1;j<t;++j){
            if(depth>0&&count>uint64_t(search.childLimit))return true;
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
    vector<Mat> colPerm,rowPerm;
    map<mask_t,int> names;
    map<unsigned,Choices> events;
    set<array<Choices,8>> seenEvents;
    void initialize_actions(){
        auto make=[&](const Mat& x,vector<Mat>& actions){
            Mat base{};
            for(int j=0;j<n;++j)base[j]=j;
            actions.push_back(base);
            for(int i=0;i<n;++i){
                vector<int> group;
                for(int j=0;j<n;++j)if(x[j]==x[i])group.push_back(j);
                if(group[0]!=i||group.size()<2)continue;
                int count=actions.size();
                vector<int> perm=group;
                while(next_permutation(perm.begin(),perm.end())){
                    for(int t=0;t<count;++t){
                        auto y=actions[t];
                        for(int j=0;j<int(group.size());++j)y[group[j]]=perm[j];
                        actions.push_back(y);
                    }
                }
            }
        };
        Mat columns{};
        for(int i=0;i<n;++i)for(auto v=a[i];v;v&=v-1)columns[first(v)]|=bit(i);
        make(columns,colPerm);make(a,rowPerm);
        for(int i=0;i<int(vars.size());++i){
            auto&v=vars[i];
            names[v.pair]=i;
            mask_t mask=0;
            for(int k=0;k<n;++k)if(pop(a[k]&v.pair)==1)mask|=bit(k);
            for(auto& x:v.options){
                events[stamp(v.pair,x.rows)]=x.cover;
                events[stamp(v.pair,x.rows^mask)]=x.cover;
            }
        }
    }
    void expand(int start,int end,vector<Choices>& dom){
        auto apply=[](const Mat& p,mask_t u)->mask_t{
            mask_t z=0;
            for(;u;u&=u-1)z|=bit(p[first(u)]);
            return z;
        };
        for(int e=start;e<end;++e)for(auto&f:colPerm)for(auto&g:rowPerm){
            auto code=witness[e];
            map<int,Choices> clause;
            auto term=[&](int k){
                if(!code[k])return;
                code[k]=apply(f,code[k]);code[k+1]=apply(g,code[k+1]);
                int i=names.at(code[k]);auto choices=events.at(stamp(code[k],code[k+1]));
                clause.emplace(i,dom[i]);clause[i]&=choices;
            };
            if(!code[0]){
                term(1);code[3]=apply(f,code[3]);
                for(int j=4;j<int(code.size());j+=3){code[j]=apply(g,code[j]);term(j+1);}
            }else{
                for(int j=0;j<int(code.size());j+=2)term(j);
            }
            array<Choices,8> key{};int n=0;bool useful=true;
            for(auto& item:clause){key[n]=item.first;key[n+4]=item.second;useful&=bool(item.second);++n;}
            if(!useful||!seenEvents.insert(key).second)continue;
            if(&f==&colPerm[0] && &g==&rowPerm[0])continue;
            int i=int(key[0]),j=int(key[1]),k=int(key[2]);
            Choices x=key[4],y=key[5],z=key[6];
            if(n==4)quads.push_back({{i,j,k,int(key[3])},{x,y,z,key[7]}});
            if(n==3)extra.push_back({i,j,k,x,y,z});
            if(n==2){
                for(auto r=x;r;r&=r-1)rel[i][j][first(r)]&=~y;
                for(auto r=y;r;r&=r-1)rel[j][i][first(r)]&=~x;
            }
            if(n==1)dom[i]&=~x;
            witness.push_back(move(code));
        }
    }
    using Dependencies=array<Choices,120>;
    vector<vector<int>> edges;
    Choices conflict=0;
    int activity[120]{};
    bool possible(vector<Choices>& dom){
        int t=vars.size();
        edges.assign(t,{});
        for(int i=0;i<t;++i){
            if(!dom[i])return false;
            for(int j=0;j<t;++j)if(i!=j){
                for(auto x=dom[i];x;x&=x-1)
                    if(dom[j]&~rel[i][j][first(x)]){edges[i].push_back(j);break;}
            }
        }
        return recurse(dom,Dependencies{},0);
    }
    // Some higher-arity clauses become binary after restrictions. Merge
    // them on a common ordered pair while checking support of a value.
    struct Link{Choices x,y;Choices why;int previous;};
    bool conditional_domains(vector<Choices>& dom,Dependencies& reasons,bool& change){
        int firstLink[120][120];
        for(auto& part:firstLink)fill_n(part,120,-1);
        vector<pair<int,int>> active;
        vector<Link> links;
        auto insert=[&](int i,int j,Choices x,Choices y,Choices why){
            int& head=firstLink[i][j];
            if(head<0)active.emplace_back(i,j);
            links.push_back({x,y,why,head});
            head=int(links.size())-1;
        };
        auto consider=[&](int count,const int* ids,const Choices* bans){
            int a=-1,b=-1;Choices why=0;
            for(int j=0;j<count;++j){
                int k=ids[j];
                if(!(dom[k]&bans[j]))return;
                if(dom[k]&~bans[j]){
                    if(a<0)a=j;
                    else if(b<0)b=j;
                    else return;
                }else why|=reasons[k];
            }
            if(b<0)return;
            insert(ids[a],ids[b],bans[a],bans[b],why);
            insert(ids[b],ids[a],bans[b],bans[a],why);
        };
        for(auto& c:extra){
            int ids[]={c.i,c.j,c.k};Choices bins[]={c.x,c.y,c.z};
            consider(3,ids,bins);
        }
        for(auto& c:quads)consider(4,c.idx,c.ban);
        for(auto ip:active){
            int i=ip.first,j=ip.second;
            for(auto x=dom[i];x;x&=x-1){
                auto val=low(x);
                auto left=rel[i][j][first(x)]&dom[j];
                auto why=reasons[j];
                for(int l=firstLink[i][j];l>=0;l=links[l].previous)if(links[l].x&val){
                    if(left&links[l].y){
                        why|=links[l].why;
                        left&=~links[l].y;
                        if(!left)break;
                    }
                }
                if(!left){
                    dom[i]^=val;
                    change=true;reasons[i]|=why;
                    if(!dom[i]){conflict=reasons[i];++activity[i];return false;}
                }
            }
        }
        return true;
    }

    bool recurse(vector<Choices> dom,Dependencies reasons,int level){
        int t=vars.size();
        if(++nodes >= 100000)return true;
        for(bool any=true;any;){
            any=false;
            for(auto& c:quads){
                int omit=-1;Choices depends=0;
                for(int h=0;h<4;++h){
                    auto v=c.idx[h];
                    if(!(dom[v]&c.ban[h])){omit=-2;break;}
                    if(dom[v]&~c.ban[h]){
                        if(omit>=0){omit=-2;break;}
                        omit=h;
                    }else depends|=reasons[v];
                }
                if(omit==-1){
                    conflict=depends;
                    for(auto i:c.idx)activity[i]++;
                    return false;
                }
                if(omit>=0){
                    int j=c.idx[omit];dom[j]&=~c.ban[omit];any=true;
                    reasons[j]|=depends;
                }
            }
            for(auto& c:extra){
                if(!(dom[c.i]&c.x)||!(dom[c.j]&c.y)||!(dom[c.k]&c.z))continue;
                int ids[]={c.i,c.j,c.k};Choices ban[]={c.x,c.y,c.z};
                int omit=-1;Choices depends=0;
                for(int h=0;h<3;++h){
                    if(dom[ids[h]]&~ban[h]){
                        if(omit>=0){omit=-2;break;}
                        omit=h;
                    }else depends|=reasons[ids[h]];
                }
                if(omit==-1){
                    conflict=depends;
                    for(auto i:ids)activity[i]++;
                    return false;
                }
                if(omit>=0){
                    int j=ids[omit];dom[j]&=~ban[omit];any=true;
                    reasons[j]|=depends;
                }
            }
            for(int i=0;i<t;++i){
                for(auto x=dom[i];x;x&=x-1){
                    for(int j:edges[i])if(!(rel[i][j][first(x)]&dom[j])){
                        dom[i]^=low(x);reasons[i]|=reasons[j];any=true;break;
                    }
                }
                if(!dom[i]){conflict=reasons[i];activity[i]++;return false;}
            }
            if(search.maxDepth>=7&&!any&&!conditional_domains(dom,reasons,any))return false;
        }
        int k=-1;unsigned long long best=0;
        unsigned long long score[120]{};
        for(auto& c:quads){
            bool free=false;int partial=0;
            for(int h=0;h<4;++h){
                auto v=c.idx[h];
                if(!(dom[v]&c.ban[h])){free=true;break;}
                if(dom[v]&~c.ban[h])++partial;
            }
            if(free)continue;
            unsigned coeff=partial==2?16384:partial==3?2048:512;
            for(int h=0;h<4;++h){
                int j=c.idx[h];auto used=c.ban[h]&dom[j];
                if(used!=dom[j])score[j]+=coeff*pop(used)/pop(dom[j]);
            }
        }
        for(auto& c:extra){
            if(!(dom[c.i]&c.x)||!(dom[c.j]&c.y)||!(dom[c.k]&c.z))continue;
            int ids[]={c.i,c.j,c.k};Choices ban[]={c.x,c.y,c.z};
            unsigned coeff=(!(dom[c.i]&~c.x)||!(dom[c.j]&~c.y)||!(dom[c.k]&~c.z))?16384:2048;
            for(int h=0;h<3;++h){
                int j=ids[h];auto used=ban[h]&dom[j];
                if(used!=dom[j])score[j]+=coeff*pop(used)/pop(dom[j]);
            }
        }
        for(int i=0;i<t;++i)if(pop(dom[i])>1){
            int a=0;
            for(auto x=dom[i];x;x&=x-1)
                for(int j:edges[i])
                    if(dom[j]&~rel[i][j][first(x)])a+=1024*pop(dom[j]&~rel[i][j][first(x)])/pop(dom[j]);
            score[i]+=a/pop(dom[i]);
            score[i]=score[i]*(32+min(activity[i],1000))/pop(dom[i]);
            if(score[i]>best){best=score[i];k=i;}
        }
        if(k<0){chosen.clear();for(auto v:dom)chosen.push_back(low(v));return true;}
        Choices origin=reasons[k];
        Choices flag=Choices(1)<<k;
        for(auto x=dom[k];x;x&=x-1){
            auto next=dom;next[k]=low(x);
            auto proof=reasons;proof[k]=flag;
            if(recurse(move(next),proof,level+1))return true;
            if(!(conflict&flag))return false;
            origin|=conflict^flag;
        }
        conflict=origin;return false;
    }

    bool excluded(){
        if(!build())return true;
        if(search.maxDepth>=4){
            cache.assign(1<<20,0);
            int k=0;
            for(int i=0;i<n;++i)for(int j=0;j<i;++j)pairIndex[bit(i)|bit(j)]=++k;
        }
        if(depth>0&&count>uint64_t(search.childLimit))return false;
        vector<Choices> dom;
        for(auto&v:vars)dom.push_back(v.domain);
        initialize_actions();
        for(attempts=0;attempts<search.rounds;++attempts){
            nodes=0;
            if(!possible(dom))return true;
            if(nodes>=100000)return false;
            int start=witness.size();
            if(depth==search.maxDepth||!advance(dom))return false;
            expand(start,int(witness.size()),dom);
            for(auto&v:activity)v/=2;
            if(attempts%5==0)cerr<<" ["<<attempts<<" "<<search.count<<" "<<extra.size()<<"+"<<quads.size()<<" "<<nodes<<"]";
        }
        return false;
    }
    bool direct(vector<Choices>& dom){
        int t=vars.size();
        vector<vector<Cut>> cuts(t);
        for(int i=0;i<t;++i)for(auto x:vars[i].options)if(chosen[i]&x.cover)cuts[i].push_back(x);
        unsigned got=0;
        for(int k=2;k<t;++k)for(int j=1;j<k;++j){
            auto&v=vars[k];auto&w=vars[j];
            if(v.pair&w.pair)continue;
            for(int i=0;i<j;++i){
                auto&u=vars[i];
                if((v.pair|w.pair)&u.pair)continue;
                for(auto x:cuts[k])for(auto y:cuts[j]){
                    Mat b=a;
                    toggle(b,x.rows,v.pair);toggle(b,y.rows,w.pair);
                    for(auto z:cuts[i]){
                        Mat q=b;toggle(q,z.rows,u.pair);
                        uint64_t key=(((uint64_t(stamp(v.pair,x.rows))<<20)|stamp(w.pair,y.rows))<<20)|stamp(u.pair,z.rows);if(ask(q,key)){
                            witness.push_back({v.pair,x.rows,w.pair,y.rows,u.pair,z.rows});
                            extra.push_back({k,j,i,x.cover,y.cover,z.cover});
                            if(++got>=5)return true;
                        }
                    }
                }
            }
        }
        return got>0;
    }
    bool quad(int maxTests){
        int t=vars.size();
        vector<vector<Cut>> cuts(t);
        for(int i=0;i<t;++i)for(auto x:vars[i].options)if(chosen[i]&x.cover)cuts[i].push_back(x);
        unsigned got=0;
        for(int l=3;l<t;++l)for(int k=2;k<l;++k){
            auto&v=vars[l];auto&w=vars[k];
            if(v.pair&w.pair)continue;
            for(int j=1;j<k;++j){
                auto&u=vars[j];
                if((v.pair|w.pair)&u.pair)continue;
                for(int i=0;i<j;++i){
                    auto&s=vars[i];
                    if((v.pair|w.pair|u.pair)&s.pair)continue;
                    for(auto x:cuts[l])for(auto y:cuts[k])for(auto z:cuts[j]){
                        Mat b=a;
                        toggle(b,x.rows,v.pair);toggle(b,y.rows,w.pair);toggle(b,z.rows,u.pair);
                        for(auto p:cuts[i]){
                            if(--maxTests<0)return got>0;
                            Mat q=b;toggle(q,p.rows,s.pair);
                            if(terminal(q)){
                                witness.push_back({v.pair,x.rows,w.pair,y.rows,u.pair,z.rows,s.pair,p.rows});
                                quads.push_back({{l,k,j,i},{x.cover,y.cover,z.cover,p.cover}});
                                if(++got>=(search.maxDepth>=7?16u:8u))return true;
                            }
                        }
                    }
                }
            }
        }
        return got>0;
    }
    bool advance(vector<Choices>& dom){
        if(search.maxDepth>=7&&attempts%2==1&&quad(200000))return true;
        if(search.maxDepth==6&&attempts%3==2&&quad(100000))return true;
        if(search.maxDepth==1)return direct(dom);
        if(search.maxDepth<=3)return fresh(dom);
        if((attempts%3)!=2&&direct(dom))return true;
        if(fresh(dom))return true;
        if(direct(dom))return true;
        return search.maxDepth>=6&&quad(100000000);
    }
    int pairIndex[8192]{};
    vector<uint64_t> cache;
    inline unsigned stamp(mask_t p,mask_t u){return (pairIndex[p]<<13)|u;}
    bool ask(const Mat& b,uint64_t key){
        if(cache.empty())return terminal(b);
        auto& v=cache[(key*0x9e3779b97f4a7c15ull)>>(64-20)];
        if((v>>1)==key)return v&1;
        bool ans=terminal(b);
        v=(key<<1)|ans;
        return ans;
    }
    bool fresh(vector<Choices>& dom){
        int t=vars.size();
        vector<vector<Cut>> cuts(t);
        for(int i=0;i<t;++i)for(auto x:vars[i].options)if(chosen[i]&x.cover)cuts[i].push_back(x);
        unsigned got=0;
        for(int i=0;i<t;++i){
            auto&v=vars[i];
            for(auto x:cuts[i]){
                Mat b=a;
                toggle(b,x.rows,v.pair);
                Mat col{};
                for(int r=0;r<n;++r)for(auto e=b[r];e;e&=e-1)col[first(e)]|=bit(r);
                for(auto f=v.pair;f;f&=f-1)for(auto g=all^v.pair;g;g&=g-1){
                    mask_t X=col[first(f)]&~col[first(g)],Y=col[first(g)]&~col[first(f)];
                    int m=pop(X);if(m<2||m>(search.maxDepth==2?2:4))continue;
                    mask_t middle=low(f)|low(g);
                    mask_t xx[16]={},yy[16]={};
                    for(int z=0;z<m;++z){
                        for(int l=0;l<(1<<z);++l){
                            xx[l+(1<<z)]=xx[l]|low(X);
                            yy[l+(1<<z)]=yy[l]|low(Y);
                        }
                        X^=low(X);Y^=low(Y);
                    }
                    Choices need=completeDomain[m];
                    int who[2]={-1,-1};
                    Choices needed[2]={0,0};
                    vector<mask_t> code{0,v.pair,x.rows,middle};
                    while(need){
                        auto fixed=low(need);
                        bool proved=false;
                        int stage=0;
                        for(stage=0;stage<3&&!proved;++stage)for(auto z:repertoire[m])if(z.cover&fixed){
                            auto moved=xx[z.x]|yy[z.y];
                            Mat r=b;toggle(r,moved,middle);
                            if(stage==0){
                                uint64_t key=((uint64_t(stamp(v.pair,x.rows))<<20)|stamp(middle,moved))<<20;if(!ask(r,key))continue;
                                code.push_back(moved);code.push_back(0);code.push_back(0);
                                need&=~z.cover;proved=true;break;
                            }
                            for(int j=0;j<t&&!proved;++j){
                                int id=who[0]==j?0:who[1]==j?1:-1;
                                if(stage==1&&id<0)continue;
                                if(stage==2&&(id>=0||who[1]>=0))continue;
                                auto&w=vars[j];if(w.pair&(v.pair|middle))continue;
                                for(auto y:cuts[j]){
                                    Mat q=r;toggle(q,y.rows,w.pair);
                                    uint64_t key=(((uint64_t(stamp(v.pair,x.rows))<<20)|stamp(middle,moved))<<20)|stamp(w.pair,y.rows);if(!ask(q,key))continue;
                                    code.push_back(moved);code.push_back(w.pair);code.push_back(y.rows);
                                    if(id<0){
                                        id=who[0]<0?0:1;who[id]=j;needed[id]=y.cover;
                                    }else needed[id]&=y.cover;
                                    need&=~z.cover;proved=true;break;
                                }
                            }
                            if(proved)break;
                        }
                        if(!proved)break;
                    }
                    if(need)continue;
                    witness.push_back(move(code));
                    if(who[0]<0){
                        dom[i]&=~x.cover;return true;
                    }
                    if(who[1]>=0){
                        extra.push_back({i,who[0],who[1],x.cover,needed[0],needed[1]});
                    }else{
                        int j=who[0];Choices y=needed[0];
                        for(auto r=x.cover;r;r&=r-1)rel[i][j][first(r)]&=~y;
                        for(auto r=y;r;r&=r-1)rel[j][i][first(r)]&=~x.cover;
                    }
                    if(++got>=5)return true;
                }
            }
        }
        return got>0;
    }
};
bool Search::solve(const Mat& a,int depth){
    if(yes.count(a))return true;
    if(no.count(a))return false;
    if(depth>0&&++descendants>3000)return false;
    // Search only. A timeout does not imply a counterexample.
    Csp game(a,*this,depth);
    bool success=game.excluded();cerr<<" rounds="<<game.attempts<<" extra="<<game.extra.size()<<" nodes="<<game.nodes<<" ";if(success){
        proof.push_back(Block{a,move(game.witness)});
        yes.insert(a);return true;
    }
    no.insert(a);return false;
}
int main(int argc,char** argv){
    if(argc!=6)return 2;
    n=stoi(argv[1]); d=stoi(argv[2]);
    demand(((n==11&&d==5)||(n==13&&d==4))&&stoi(argv[3])>=4&&stoi(argv[4])==d,"unsupported dimensions");
    all=bit(n)-1;prepare();
    Mat a{};
    int t=0,solved=0;
    uint64_t work=0;
    while(cin>>a[0]){
        for(int i=1;i<n;++i)demand(bool(cin>>a[i]),"bad root");
        Search game(a,stoi(argv[3]),stoi(argv[4]),stoi(argv[5]));
        bool r=game.solve(a,0);
        work+=game.count;t++;solved+=r;
        for(int i=0;i<n;++i)cout<<a[i]<<" ";
        cout<<(r?int(game.proof.size()):-1)<<"\n";
        if(r)for(auto& block:game.proof){
            for(int i=0;i<n;++i)cout<<block.state[i]<<" ";
            cout<<-int(block.witness.size())<<"\n";
            for(auto& clause:block.witness){
                for(auto x:clause)cout<<x<<" ";
                cout<<"\n";
            }
        }
        if(true)
            cerr<<t<<" child="<<game.descendants<<" ok="<<r<<" solved="<<solved<<" tests="<<work<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
        cout.flush();
    }
}
