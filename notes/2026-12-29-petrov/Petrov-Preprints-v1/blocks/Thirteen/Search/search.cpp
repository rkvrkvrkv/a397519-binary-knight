// Heuristic generator for 13 rows, d=4, with optional external SAT.
// Generated blocks must be checked by the separate decoder.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using mask_t = unsigned;
constexpr int MAX_N=16, MAX_D=6;
using Mat = array<mask_t,MAX_N>;
using Grps = array<mask_t,MAX_N>;
int n,d;
mask_t all;
static inline int pop(mask_t v){ return __builtin_popcount(v); }
static inline int first(mask_t v){ return __builtin_ctz(v); } // precondition v != 0
static inline mask_t bit(int i){return 1u<<i;}
static inline mask_t low(mask_t v){return v & -v;}
void demand(bool yes,const string& what){if(!yes) throw runtime_error(what);}
uint64_t complete=0, canonical=0, sym_count=0, seen_moves=0, seen_perms=0;
array<uint64_t,MAX_N+1> prefixes{};

// Compare to a fixed target using the stabilizer of its previous rows.
// Group j consists of columns with a common bit prefix in the target.
// For a trial next row its largest image has the ones first in every group.
// Thus agreement of prefix lengths can be checked by comparing counts.
struct Target {
    int want[13][7]{};
    int k;
    Target(const Mat& a,int len):k(len){
        int deg[13]{};
        for(int z=0;z<len;z++){
           for(mask_t x=a[z];x;x&=x-1) ++want[z][deg[first(x)]++];
        }
    }
    bool dfs(const Mat& a,mask_t rem,const Grps& cells,int z) const{
        mask_t tie=0,prev=0;
        for(mask_t r=rem;r;r&=r-1){
            auto x=a[first(r)];
            if(x==prev) continue;
            prev=x;int j=5;
            for(;j>=0;j--){
               int delta=pop(x&cells[j])-want[z][j];
               if(delta>0)return true;
               if(delta<0)break;
            }
            if(j<0)tie|=low(r);
        }
        if(z+1==k)return false;
        while(tie){
            auto pick=low(tie);tie^=pick;auto x=a[first(pick)];
            Grps next{};
            for(int j=0;j<6;j++){
               next[j+1]|=cells[j]&x;
               next[j]|=cells[j]&~x;
            }
            if(dfs(a,rem^pick,next,z+1))return true;
        }
        return false;
    }
    bool larger(const Mat& a) const{
       Grps init{};init[0]=all;
       return dfs(a,bit(k)-1,init,0);
    }
};

// A symmetric column-to-row relabelling preserves the pairwise intersection
// sizes, in addition to the required cross-bit identities. Search over all
// bijections compatible with these two necessary constraints.
struct Symmetry {
    const Mat& a;
    Mat col{};
    mask_t row_inter[MAX_N][MAX_D+1]{};
    int col_inter[MAX_N][MAX_N];
    explicit Symmetry(const Mat& a):a(a){}
    bool solve(mask_t todo, const Mat& choices) const {
        if(!todo)return true;
        int i=-1, best=MAX_N+1;
        for(mask_t u=todo;u;u&=u-1){
            int j=first(u), count=pop(choices[j]);
            if(!count)return false;
            if(count<best){best=count; i=j;}
        }
        auto rest=todo^bit(i);
        for(mask_t rr=choices[i];rr;rr&=rr-1){
            int r=first(rr);
            Mat fresh;
            mask_t u=rest;
            for(;u;u&=u-1){
                int j=first(u);
                mask_t legal=(a[r]&bit(j))?col[i]:(all^col[i]);
                fresh[j]=choices[j]&legal&~bit(r)&row_inter[r][col_inter[i][j]];
                if(!fresh[j])break;
            }
            if(!u && solve(rest,fresh))return true;
        }
        return false;
    }
    bool check(){
        for(int i=0;i<n;++i)
            for(mask_t b=a[i];b;b&=b-1)col[first(b)]|=bit(i);
        uint64_t rc[MAX_N]{}, cc[MAX_N]{};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int x=pop(a[i]&a[j]), y=pop(col[i]&col[j]);
            row_inter[i][x]|=bit(j);
            col_inter[i][j]=y;
            rc[i]+=bit(5*x);
            cc[i]+=bit(5*y);
        }
        Mat choices{};
        for(int i=0;i<n;++i){
            for(int j=0;j<n;++j)if(cc[i]==rc[j])choices[i]|=bit(j);
            if(!choices[i])return false;
        }
        return solve(all, choices);
    }
};


#include <immintrin.h>
#include <map>
#include <ctime>

#include <unordered_map>
#include <ctime>
#include <numeric>
using namespace std;
// A block in a printed proof contains the matrix and a list of forbidden
// joint switches. All selected column pairs have <=5 exclusive rows per
// side. Larger domains can be ignored without creating spurious proofs.

#include <cmath>
struct Block{
    Mat state;
    vector<vector<mask_t>> witness;
};
unsigned long long budget=1000000000;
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
int anchor=0;
void chooseSix(int r,bool onLeft,vector<Template>& out,Choices& initial){
   vector<Template> raw;
   for(mask_t x=1;x<32;x++)for(mask_t y=1;y<64;y++)
      if(pop(x)==pop(y))raw.push_back({x,y,0});
   int p[6]={0,1,2,3,4,5};
   int count=0;
   do{
      int inv[6];for(int i=0;i<6;i++)inv[p[i]]=i;
      int* q=onLeft?p:inv;
      if(!is_sorted(q,q+r))continue;
      for(auto& c:raw){
         mask_t y=0;
         for(auto t=c.x;t;t&=t-1)y|=bit(p[first(t)]);
         if(c.y==y)c.cover|=Choices(1)<<count;
      }
      ++count;
   }while(next_permutation(p,p+6));
   for(auto c:raw)if(c.cover)out.push_back(c);
   initial=(Choices(1)<<count)-1;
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
    struct Quad{int idx[6];Choices ban[6];int n=4;};
    vector<Quad> quads;
    vector<Choices> chosen;
    int attempts=0;

    uint64_t count=0;
    int nodes=0;
    Csp(const Mat& a,Search& s,int depth):a(a),search(s),depth(depth){}
    static inline __m512i signature(__m512i rows,const mask_t *v){
        __m512i sig=_mm512_setzero_si512();
        const __m512i kinds=_mm512_setr_epi32(1,16,256,4096,65536,1048576,16777216,0,0,0,0,0,0,0,0,0);
        #pragma GCC unroll 13
        for(int i=0;i<13;++i){
            auto sizes=_mm512_popcnt_epi32(_mm512_and_si512(rows,_mm512_set1_epi32(v[i])));
            sig=_mm512_add_epi32(sig,_mm512_permutexvar_epi32(sizes,kinds));
        }
        return sig;
    }
    static inline bool symmetrical(const Mat& b,__m512i rows){
        alignas(64) mask_t col[16]={};
        #pragma GCC unroll 13
        for(int i=0;i<13;++i)col[i]=_mm512_test_epi32_mask(rows,_mm512_set1_epi32(1<<i))&8191;
        auto cols=_mm512_load_si512(col);
        auto u=signature(rows,b.data()),v=signature(cols,col);
        alignas(64) mask_t cc[16];
        _mm512_store_si512(cc,v);
        unsigned avail=8191;
        for(int i=0;i<13;++i){
            auto hits=avail&_mm512_cmpeq_epi32_mask(u,_mm512_set1_epi32(cc[i]));
            if(!hits)return false;
            avail^=low(hits);
        }
        return Symmetry(b).check();
    }
    inline bool terminal(const Mat& b){
        ++count;if(++search.count>budget)throw 1;
        auto row=_mm512_loadu_si512(b.data());
        int repeat=search.copies;
        auto clashes=_mm512_conflict_epi32(row);
        mask_t repeated=_mm512_cmpneq_epi32_mask(clashes,_mm512_setzero_si512())&8191;
        while(repeated){
            int r=first(repeated);
            auto x=_mm512_set1_epi32(b[r]);
            mask_t equal=_mm512_cmpeq_epi32_mask(row,x)&8191;
            repeated&=~equal;
            if(pop(equal)<repeat)continue;
            if(pop(equal)>repeat)return true;
            Grps groups{};
            groups[repeat]=b[r];groups[0]=all^b[r];
            if(search.goal.dfs(b,8191^equal,groups,repeat))return true;
            if(d==6){
                Mat alt{};for(int z=0;z<n;z++)alt[z]=all^b[z];
                swap(groups[0],groups[repeat]);
                if(search.goal.dfs(alt,8191^equal,groups,repeat))return true;
            }
        }
        return symmetrical(b,row);
    }
    void toggle(Mat& b,mask_t rows,mask_t pair){
        for(;rows;rows&=rows-1)b[first(rows)]^=pair;
    }
    int six=0;
    bool build(){
        int remaining=anchor;
        if(search.childLimit==6){
            int previous[13]{};
            for(int i=0;i<n;i++)for(auto u=a[i];u;u&=u-1)previous[first(u)]|=bit(i);
            for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((previous[i]^previous[j])==8191 && remaining--==0)six=bit(i)|bit(j);
        }
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            auto pair=bit(i)|bit(j);
            mask_t X=0,Y=0;
            for(int t=0;t<n;++t){
                if((a[t]&pair)==bit(i))X|=bit(t);
                if((a[t]&pair)==bit(j))Y|=bit(t);
            }
            int m=pop(X);
            if(m<2||m>search.childLimit||(m==6&&pair!=six))continue;
            vector<Template> temp;
            Choices initial;
            if(m==6)chooseSix(search.copies,(X&1)!=0,temp,initial);
            else initial=completeDomain[m];
            mask_t x[64]={},y[64]={};
            for(int z=0;z<m;++z){
                for(int u=0;u<(1<<z);++u){
                    x[u+(1<<z)]=x[u]|low(X);
                    y[u+(1<<z)]=y[u]|low(Y);
                }
                X^=low(X);Y^=low(Y);
            }
            Variable v{pair,initial,{},pop(initial)};
            for(auto c:(m==6?temp:repertoire[m]))v.options.push_back({x[c.x]|y[c.y],c.cover});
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
    set<array<Choices,12>> seenEvents;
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
        if(six){
           colPerm.erase(remove_if(colPerm.begin(),colPerm.end(),[&](auto& p){
              for(mask_t u=six;u;u&=u-1)if(p[first(u)]!=first(u))return true;
              return false;
           }),colPerm.end());
           rowPerm.erase(remove_if(rowPerm.begin(),rowPerm.end(),[&](auto& p){
              for(int i=0;i<search.copies;i++)if(p[i]!=i)return true;
              return false;
           }),rowPerm.end());
        }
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
                int i=names.at(code[k]);auto choices=events[stamp(code[k],code[k+1])];
                clause.emplace(i,dom[i]);clause[i]&=choices;
            };
            if(code[0]==2){
                term(1);term(3);code[5]=apply(f,code[5]);
                for(int j=6;j<int(code.size());j+=3){code[j]=apply(g,code[j]);term(j+1);}
            }else if(!code[0]){
                term(1);code[3]=apply(f,code[3]);
                for(int j=4;j<int(code.size());j+=3){code[j]=apply(g,code[j]);term(j+1);}
            }else{
                for(int j=0;j<int(code.size());j+=2)term(j);
            }
            array<Choices,12> key{};int n=0;bool useful=true;
            for(auto& item:clause){key[n]=item.first;key[n+6]=item.second;useful&=bool(item.second);++n;}
            if(!useful||!seenEvents.insert(key).second)continue;
            if(&f==&colPerm[0] && &g==&rowPerm[0])continue;
            int i=int(key[0]),j=int(key[1]),k=int(key[2]);
            Choices x=key[6],y=key[7],z=key[8];
            if(n>=4){
                Quad rule{};rule.n=n;
                for(int h=0;h<n;++h){rule.idx[h]=int(key[h]);rule.ban[h]=key[h+6];}
                quads.push_back(rule);
            }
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
#ifdef EXTERNAL_SAT
    int startSAT=0;
    bool possible(vector<Choices>& dom){
        int t=vars.size();
        if(!startSAT){
            cout<<"DOM";
            for(auto&v:vars)cout<<" "<<(unsigned)v.domain;
            cout<<endl;
        }
        for(;startSAT<int(witness.size());startSAT++){
            auto&code=witness[startSAT];
            auto term=[&](int k){
                if(!code[k])return;
                int i=names.at(code[k]);auto choices=events.at(stamp(code[k],code[k+1]));
                cout<<i<<" "<<(unsigned)choices<<" ";
            };
            if(code[0]==2){
                term(1);term(3);
                for(int j=6;j<int(code.size());j+=3)term(j+1);
            }else if(!code[0]){
                term(1);
                for(int j=4;j<int(code.size());j+=3)term(j+1);
            }else{
                for(int j=0;j<int(code.size());j+=2)term(j);
            }
            cout<<"\n";
        }
        cout<<"GO\n"<<flush;
        core=dom;chosen.clear();
        for(int i=0;i<t;i++){
            int z;if(!(cin>>z))throw 1;
            if(z<0)return false;chosen.push_back(1u<<z);
        }
        return true;
    }
#else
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
#endif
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
        for(auto& c:quads)consider(c.n,c.idx,c.ban);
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
        if(++nodes >= 200000)return true;
        for(bool any=true;any;){
            any=false;
            for(auto& c:quads){
                int omit=-1;Choices depends=0;
                for(int h=0;h<c.n;++h){
                    auto v=c.idx[h];
                    if(!(dom[v]&c.ban[h])){omit=-2;break;}
                    if(dom[v]&~c.ban[h]){
                        if(omit>=0){omit=-2;break;}
                        omit=h;
                    }else depends|=reasons[v];
                }
                if(omit==-1){
                    conflict=depends;
                    for(int h=0;h<c.n;++h)activity[c.idx[h]]++;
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
        if(level==0)core=dom;
        int k=-1;unsigned long long best=0;
        unsigned long long score[120]{};
        for(auto& c:quads){
            bool free=false;int partial=0;
            for(int h=0;h<c.n;++h){
                auto v=c.idx[h];
                if(!(dom[v]&c.ban[h])){free=true;break;}
                if(dom[v]&~c.ban[h])++partial;
            }
            if(free)continue;
            unsigned coeff=partial==2?16384:partial==3?2048:512;
            for(int h=0;h<c.n;++h){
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
        if(search.rounds>1&&search.maxDepth>=4){
            cache.assign(1<<20,0);
            int k=0;
            for(int i=0;i<n;++i)for(int j=0;j<i;++j)pairIndex[bit(i)|bit(j)]=++k;
        }
        if(depth>0&&count>uint64_t(search.childLimit))return false;
        vector<Choices> dom;
        for(auto&v:vars)dom.push_back(v.domain);
        if(search.rounds>1){
            initialize_actions();
            never.assign(1<<20,0);
        }
        for(attempts=0;attempts<search.rounds;++attempts){
            nodes=0;
            if(!possible(dom))return true;
            if(nodes>=200000)return false;
            int start=witness.size();
            if(search.rounds==1||depth==search.maxDepth||!advance(dom))return false;
            expand(start,int(witness.size()),dom);
            for(auto&v:activity)v/=2;
            if(attempts%5==0)cerr<<" ["<<attempts<<" "<<search.count<<" "<<extra.size()<<"+"<<quads.size()<<" "<<nodes<<"]";
        }
        return false;
    }
    vector<uint64_t> never;
    uint64_t& failed(uint64_t t){
        return never[(t*0x9e3779b97f4a7c15ull)>>(64-20)];
    }
    inline uint64_t state(int i){
        return uint64_t(128*i+first(chosen[i])+1);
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
                auto digits=(state(k)<<28)|(state(j)<<14)|state(i);
                auto& known=failed(digits);
                if(known==digits)continue;
                auto prev=got;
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
                if(prev==got)known=digits;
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
                    auto digits=(state(l)<<42)|(state(k)<<28)|(state(j)<<14)|state(i);
                    auto& known=failed(digits);
                    if(known==digits)continue;
                    auto prev=got;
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
                    if(prev==got)known=digits;
                }
            }
        }
        return got>0;
    }
    vector<Choices> core;
    vector<uint64_t> missed;
    // Search low-cost switches from all disjoint column pairs.
    // Hashes are only for skipping failed candidates. A hit can only skip work.
    bool focused(int maxTests,int initial,int step,bool longFirst){
        struct Action{int index;mask_t pair,rows;Choices cover;int cost;unsigned rank;uint64_t stamp;};
        vector<Action> allMoves;
        for(int i=0;i<int(vars.size());++i){
            auto&v=vars[i];
            for(auto x:v.options)if(chosen[i]&x.cover){
                unsigned seed=stamp(v.pair,x.rows);
                auto hit=pop(x.cover&core[i]);
                int cost=int(16*log2(double(pop(core[i]))/hit)+0.5);
                unsigned rank=(attempts*0x83a7394du+seed)*0x9c5638a9u;
                uint64_t hash=uint64_t(seed)*0x9e3779b97f4a7c15ull;
                hash=(hash^(hash>>29))*0xd6e8feb86659fd93ull;
                allMoves.push_back({i,v.pair,x.rows,x.cover,cost,rank,hash});
            }
        }
        sort(allMoves.begin(),allMoves.end(),[](auto&x,auto&y){return x.cost==y.cost?x.rank<y.rank:x.cost<y.cost;});
        if(missed.empty())missed.assign(1<<20,0);
        int got=0,total=int(allMoves.size());
        Quad clause{};
        vector<mask_t> code(12);
        int steps=0;
        auto visit=[&](auto&self,int goal,int h,int pos,mask_t used,int cost,Mat b,uint64_t mark)->bool{
            if(h==goal){
                if(--steps<0)return true;
                auto& slot=missed[mark>>(64-20)];
                if(slot==mark)return false;
                if(--maxTests<0)return true;
                if(!terminal(b)){slot=mark;return false;}
                witness.emplace_back(code.begin(),code.begin()+2*h);
                if(h==3)extra.push_back({clause.idx[0],clause.idx[1],clause.idx[2],clause.ban[0],clause.ban[1],clause.ban[2]});
                else{clause.n=h;quads.push_back(clause);}
                return ++got>=5;
            }
            for(int j=pos;j<total;++j){
                auto&x=allMoves[j];
                if(x.cost*(goal-h)>cost)break;
                if(x.pair&used)continue;
                if(--steps<0)return true;
                code[h*2]=x.pair;code[h*2+1]=x.rows;
                clause.idx[h]=x.index;clause.ban[h]=x.cover;
                Mat r=b;toggle(r,x.rows,x.pair);
                if(self(self,goal,h+1,j+1,used|x.pair,cost-x.cost,r,mark^x.stamp))return true;
            }
            return false;
        };
        int requested=maxTests;
        for(int bound=initial;bound<=240;bound+=step){
            for(int j=0;j<4;++j){
                int goal=longFirst?6-j:3+j;
                steps=requested*5;
                visit(visit,goal,0,0,0,bound,a,0);
                if(got>=5||maxTests<=0)return got!=0;
            }
            if(got)return true;
        }
        return got!=0;
    }
    vector<uint64_t> rejecting;
    bool bridge(vector<Choices>& dom,int limit,bool crossOnly){
        struct Action{int var;mask_t pair,rows;Choices cover;unsigned cost;};
        vector<Action> allCuts;
        vector<vector<Cut>> cuts(vars.size());
        vector<int> order(vars.size());
        iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int i,int j){return pop(core[i])<pop(core[j]);});
        for(int i:order){
            auto&v=vars[i];
            for(auto&x:v.options)if(chosen[i]&x.cover){
                cuts[i].push_back(x);
                unsigned score=unsigned(16*log2(double(pop(core[i]))/pop(core[i]&x.cover))+0.5);
                allCuts.push_back({i,v.pair,x.rows,x.cover,score});
            }
            stable_sort(cuts[i].begin(),cuts[i].end(),[&](auto&x,auto&y){return pop(core[i]&x.cover)>pop(core[i]&y.cover);});
        }
        stable_sort(allCuts.begin(),allCuts.end(),[](auto&x,auto&y){return x.cost<y.cost;});
        if(rejecting.empty())rejecting.assign(1<<20,0);
        int got=0,total=int(allCuts.size());
        Mat cols{};
        for(int r=0;r<n;++r)for(auto x=a[r];x;x&=x-1)cols[first(x)]|=bit(r);
        for(int u=1;u<total;++u)for(int v=0;v<u;++v){
            auto p=allCuts[u],q=allCuts[v];
            if(p.pair&q.pair)continue;
            Mat b=a;toggle(b,p.rows,p.pair);toggle(b,q.rows,q.pair);
            mask_t used=p.pair|q.pair;
            for(mask_t j=used;j;j&=j-1){
                mask_t active=low(j);
                mask_t other=(active&p.pair)?q.pair:p.pair;
                if(active&q.pair)other=0;
                if(!crossOnly)other|=all^used;
                for(;other;other&=other-1){
                    mask_t r=active|low(other);
                    int k=first(active),l=first(other);
                    mask_t left=cols[k]^(p.pair&active?p.rows:q.rows);
                    mask_t right=cols[l]^(low(other)&used?q.rows:0);
                    mask_t X=left&~right,Y=right&~left;
                    if(pop(X)!=2)continue;
                    uint64_t base=(((uint64_t(stamp(p.pair,p.rows))<<20)|stamp(q.pair,q.rows))<<7)|pairIndex[r];
                    int id[2]={-1,-1};
                    Choices allowed[2]{};
                    vector<mask_t> code{2,p.pair,p.rows,q.pair,q.rows,r};
                    bool ok=true;
                    for(mask_t f=Y;f;f&=f-1){
                        mask_t moved=low(X)|low(f);
                        Mat child=b;toggle(child,moved,r);
                        int h=f==Y?0:1;
                        uint64_t key=base*2+h;
                        auto& known=rejecting[(key*0x9e3779b97f4a7c15ull)>>(64-20)];
                        if(known!=key){
                            if(--limit<0)return got!=0;
                            if(terminal(child)){
                                code.insert(code.end(),{moved,0,0});continue;
                            }
                            known=key;
                        }
                        bool solved=false;
                        for(int i:order){
                            auto&s=vars[i];
                            if(s.pair&(used|r))continue;
                            auto item=(key<<14)|state(i);
                            auto& slot=rejecting[(item*0x9e3779b97f4a7c15ull)>>(64-20)];
                            if(slot==item)continue;
                            for(auto&z:cuts[i]){
                                if(--limit<0)return got!=0;
                                Mat y=child;toggle(y,z.rows,s.pair);
                                if(!terminal(y))continue;
                                code.insert(code.end(),{moved,s.pair,z.rows});
                                id[h]=i;allowed[h]=z.cover;
                                solved=true;break;
                            }
                            if(solved)break;
                            slot=item;
                        }
                        if(!solved){ok=false;break;}
                    }
                    if(!ok)continue;
                    witness.push_back(move(code));
                    if(id[0]<0&&id[1]<0){
                        for(auto x=p.cover;x;x&=x-1)rel[p.var][q.var][first(x)]&=~q.cover;
                        for(auto y=q.cover;y;y&=y-1)rel[q.var][p.var][first(y)]&=~p.cover;
                    }else if(id[0]>=0&&id[1]>=0&&id[0]!=id[1]){
                        quads.push_back({{p.var,q.var,id[0],id[1]},{p.cover,q.cover,allowed[0],allowed[1]}});
                    }else{
                        int t=max(id[0],id[1]);
                        Choices z=id[0]<0?allowed[1]:id[1]<0?allowed[0]:allowed[0]&allowed[1];
                        extra.push_back({p.var,q.var,t,p.cover,q.cover,z});
                    }
                    if(++got>=8)return true;
                }
            }
        }
        return got>0;
    }
    bool advance(vector<Choices>& dom){
        if(search.maxDepth==19){
            if(bridge(dom,240000,attempts%3==0))return true;
            if(focused(80000,50,24,false))return true;
            if(bridge(dom,900000,false))return true;
            if(direct(dom))return true;
            return fresh(dom);
        }

        if(search.maxDepth>=11){
            if(search.maxDepth==12&&attempts%3==1&&fresh(dom))return true;
            if(focused(50000,56,28,attempts%2==1))return true;
            if(search.maxDepth==13&&attempts%2==1&&quad(100000))return true;
            if(focused(200000,104,24,false))return true;
            if(attempts%2==0&&fresh(dom))return true;
            if(direct(dom))return true;
            if(fresh(dom))return true;
            return focused(800000,132,36,true);
        }

        if(search.maxDepth==10&&attempts%3==0&&fresh(dom))return true;
        if(search.maxDepth==9&&attempts%2==1&&quad(80000))return true;
        if(search.maxDepth==7&&attempts%2==1&&quad(200000))return true;
        if(search.maxDepth>=10&&attempts%3==2&&quad(200000))return true;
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
                                auto digits=(1ull<<62)|(uint64_t(stamp(v.pair,x.rows))<<34)|(uint64_t(stamp(middle,moved))<<14)|state(j);
                                auto& known=failed(digits);
                                if(known==digits)continue;
                                for(auto y:cuts[j]){
                                    Mat q=r;toggle(q,y.rows,w.pair);
                                    uint64_t key=(((uint64_t(stamp(v.pair,x.rows))<<20)|stamp(middle,moved))<<20)|stamp(w.pair,y.rows);if(!ask(q,key))continue;
                                    code.push_back(moved);code.push_back(w.pair);code.push_back(y.rows);
                                    if(id<0){
                                        id=who[0]<0?0:1;who[id]=j;needed[id]=y.cover;
                                    }else needed[id]&=y.cover;
                                    need&=~z.cover;proved=true;break;
                                }
                                if(!proved)known=digits;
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
    if(argc>=7)budget=stoull(argv[6]);if(argc==8)anchor=stoi(argv[7]);if(argc<6)return 2;
    n=stoi(argv[1]); d=stoi(argv[2]);
    demand((n==13&&d==4)&&stoi(argv[3])>=4&&stoi(argv[4])<=6,"unsupported dimensions");
    all=bit(n)-1;prepare();
    Mat a{};
    int t=0,solved=0;
    uint64_t work=0;
    while(cin>>a[0]){
        for(int i=1;i<n;++i)demand(bool(cin>>a[i]),"bad root");
        Search game(a,stoi(argv[3]),stoi(argv[4]),stoi(argv[5]));
        bool r=false;try{r=game.solve(a,0);}catch(int){}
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
