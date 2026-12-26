// Independent finite verification of the Cartesian argument.
// Build all degree charts from scratch and use only roots already
// verified by the simultaneous-switch decoder.
#include <iostream>
#include <array>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <map>
#include <numeric>
#include <algorithm>
#include <fstream>
#include <vector>
#include <stdexcept>
using namespace std;
using Word=unsigned long long;
static int bits(Word x){return __builtin_popcountll(x);}
static unsigned first(Word x){return __builtin_ctzll(x);}
static void check(bool b){if(!b)throw runtime_error("Cartesian certificate error");}
using Graph=array<int,6>;
using Order=array<int,9>;
struct Mask{
    array<Word,4> a{};
    void add(int k){a[k>>6]|=1ULL<<(k&63);}
    void erase(int k){a[k>>6]&=~(1ULL<<(k&63));}
    bool test(int k)const{return (a[k>>6]>>(k&63))&1;}
    explicit operator bool()const{return a[0]|a[1]|a[2]|a[3];}
    bool subset(Mask b)const{
        for(int i=0;i<4;i++)if(a[i]&~b.a[i])return false;
        return true;
    }
    bool operator==(const Mask& b)const{return a==b.a;}
    bool operator<(const Mask& b)const{return a<b.a;}
    Mask operator&(Mask b)const{for(int i=0;i<4;i++)b.a[i]&=a[i];return b;}
    Mask operator|(Mask b)const{for(int i=0;i<4;i++)b.a[i]|=a[i];return b;}
    int pop()const{return bits(a[0])+bits(a[1])+bits(a[2])+bits(a[3]);}
    int take(){
        for(int i=0;i<4;i++)if(a[i]){
            int z=first(a[i]);a[i]&=a[i]-1;return 64*i+z;
        }
        throw runtime_error("empty mask");
    }
};
struct HashMask{
    size_t operator()(const Mask& m)const{
        size_t z=83;
        for(auto w:m.a)z=(z^(w+0x41ce2023))*0x9e3779b97f4a7c15ULL;
        return z;
    }
};
struct Game{
    int r,h,n,m;
    Order x{};
    vector<Graph> list;
    map<Graph,int> ids;
    vector<vector<Mask>> responses;
    vector<vector<int>> symmetry;
    vector<Mask> legal;
    Mask all;
    unordered_map<Mask,Mask,HashMask> memo;
    unordered_set<Mask,HashMask> seen;
    explicit Game(int r):r(r),h(6-r),n(12-r){
        check(r==3||r==4);
        if(r==3)x={5,4,3,2,2,1,1,0,0};
        else x={3,3,2,2,1,1,0,0};
        Graph g{};
        list_graphs(g,0,1,x);
        m=int(list.size());
        check(m==(r==3?208:56));
        for(int i=0;i<m;++i)all.add(i);
        legal.assign(m,all);
        responses.resize(m);
        Order perm{};
        iota(perm.begin(),perm.end(),0);
        do{
            bool ok=true;
            for(int i=0;i<n;i++)if(x[i]!=x[perm[i]])ok=false;
            if(!ok)continue;
            vector<int> action;
            for(auto& old:list){
                Graph q{};
                for(int j=0;j<6;j++)for(int v=0;v<n;v++)
                   if(old[j]>>v&1)q[j]|=1<<perm[v];
                sort(q.begin(),q.end());
                action.push_back(ids.at(q));
            }
            if(find(symmetry.begin(),symmetry.end(),action)==symmetry.end())symmetry.push_back(action);
        }while(next_permutation(perm.begin(),perm.begin()+n));
    }
    void list_graphs(Graph& g,int k,int lower,Order left){
        if(k==6){
            for(int i=0;i<n;i++)check(!left[i]);
            ids[g]=list.size();list.push_back(g);
            return;
        }
        for(int e=lower;e<(1<<n);++e)if(bits(e)==h){
            Order d=left;bool ok=true;
            for(int i=0;i<n;i++){
                d[i]-=(e>>i)&1;
                if(d[i]<0||d[i]>5-k){ok=false;break;}
            }
            if(ok){g[k]=e;list_graphs(g,k+1,e,d);}
        }
    }
    void addseed(const array<int,12>& a){
        for(int i=0;i<r;i++)check(a[i]==4032);
        Graph p{},q{};
        for(int i=0;i<n;i++){
            int row=a[r+i];
            check(row>=0&&row<4096&&bits(row)==6&&bits(row&4032)==x[i]);
            for(int j=0;j<6;j++){
                if(row&(1<<(6+j)))p[j]|=1<<i;
                if(!(row&(1<<j)))q[j]|=1<<i;
            }
        }
        sort(p.begin(),p.end());sort(q.begin(),q.end());
        int a0=ids.at(p),b0=ids.at(q);
        for(auto& t:symmetry){
           legal[t[a0]].erase(t[b0]);
           legal[t[b0]].erase(t[a0]);
        }
    }
    struct Decision{
        int i,j;
        // Each entry gives the possible toggles of two endpoints.
        vector<vector<int>> values;
    };
    struct Out {int used;Graph g;};
    void enumerate(int at,const vector<Decision>& vars,vector<Out>& states,
                   Mask support,unordered_set<Mask,HashMask>& out){
        if(at==int(vars.size())){out.insert(support);return;}
        const auto& d=vars[at];
        int f=(1<<d.i)|(1<<d.j);
        size_t len=states.size();
        for(auto& varying:d.values){
            Mask result=support;
            for(size_t a=0;a<len;a++)if(!(states[a].used&f)){
               for(auto flip:varying){
                  Out b=states[a];
                  b.used|=f;
                  b.g[d.i]^=flip;b.g[d.j]^=flip;
                  states.push_back(b);
                  sort(b.g.begin(),b.g.end());
                  result.add(ids.at(b.g));
               }
            }
            enumerate(at+1,vars,states,result,out);
            states.resize(len);
        }
    }
    void build(int pos){
        auto& g=list[pos];vector<Decision> vars;
        for(int i=0;i<6;++i)for(int j=i+1;j<6;++j){
            int a=g[i]&~g[j],b=g[j]&~g[i];
            if(bits(a)<2)continue;
            Decision v{i,j,{}};
            vector<int> u;
            for(int x=b;x;x&=x-1)u.push_back(x&-x);
            do{
                vector<int> flips;
                int h=0;
                for(int x=a;x;x&=x-1)flips.push_back((x&-x)|u[h++]);
                if(flips.size()==2)flips.resize(1);
                v.values.push_back(flips);
            }while(next_permutation(u.begin(),u.end()));
            vars.push_back(v);
        }
        unordered_set<Mask,HashMask> groups;
        vector<Out> outcomes={{0,g}};
        Mask support{};support.add(pos);
        enumerate(0,vars,outcomes,support,groups);
        responses[pos].assign(groups.begin(),groups.end());
        sort(responses[pos].begin(),responses[pos].end(),[](Mask a,Mask b){
            if(a.pop()!=b.pop())return a.pop()<b.pop();
            return a<b;
        });
    }
    bool admitted(int i,Mask allowed)const{
        for(auto& response:responses[i])if(response.subset(allowed))return true;
        return false;
    }
    Mask core(Mask mask){
        auto it=memo.find(mask);
        if(it!=memo.end())return it->second;
        Mask original=mask;
        while(mask){
            Mask old=mask;
            for(Mask v=old;v;){
               int i=v.take();
               if(!admitted(i,mask))mask.erase(i);
            }
            if(mask==old)break;
        }
        if(memo.size()<2000000)memo.emplace(original,mask);
        return mask;
    }
    // A mandatory set of first graphs forces the second family inside
    // the intersection of all of their compatibility lists.
    Mask available(Mask required,Mask mask){
        for(Mask v=required;v;)mask=mask&legal[v.take()];
        return core(mask);
    }
    unsigned long long branches=0;
    Mask counter_a,counter_b;
    bool find_product(Mask req){
        if(!seen.insert(req).second)return false;
        ++branches;
        Mask b=available(req,all);
        if(!b)return false;
        Mask possible;
        for(int i=0;i<m;i++)if(core(b&legal[i]))possible.add(i);
        possible=core(possible);
        if(!req.subset(possible))return false;
        Mask a=core(req);
        if(a){counter_a=a;counter_b=b;return true;}
        vector<Mask> best;
        for(Mask v=req;v;){
           int i=v.take();
           if(admitted(i,req))continue;
           vector<Mask> options;
           for(Mask add:responses[i]){
               if(!add.subset(possible))continue;
               Mask choice=add|req;
               bool dominated=false;
               for(Mask other:options)if(other.subset(choice)){dominated=true;break;}
               if(dominated||!available(add,b))continue;
               options.push_back(choice);
               if(!best.empty()&&options.size()>=best.size())break;
           }
           if(options.empty())return false;
           if(best.empty()||options.size()<best.size())best=move(options);
        }
        check(!best.empty());
        for(auto& child:best)if(find_product(child))return true;
        return false;
    }
    bool search(){
        size_t classes=0;
        for(int i=0;i<m;i++){build(i);classes+=responses[i].size();}
        cout<<"graphs="<<m<<" response-sets="<<classes<<endl;
        for(int i=0;i<m;i++){
            Mask first;first.add(i);
            if(find_product(first))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    Game g(stoi(argv[1]));
    ifstream input(argv[2]);check(bool(input));
    int roots=0;array<int,12> b;
    while(input>>b[0]){
        for(int i=1;i<12;i++)check(bool(input>>b[i]));
        g.addseed(b);++roots;
    }
    check(input.eof());
    bool found=g.search();
    cout<<"exits="<<roots<<" branches="<<g.branches<<" core-calculations="<<g.memo.size()<<"\n";
    if(found){
       cerr<<"UNCOVERED\n";
       for(Word v:g.counter_a.a)cerr<<v<<" ";cerr<<"\n";
       for(Word v:g.counter_b.a)cerr<<v<<" ";cerr<<"\n";
       return 1;
    }
    cout<<"PASS\n";
}
