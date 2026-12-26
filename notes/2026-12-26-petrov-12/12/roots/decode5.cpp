// Standalone C++17 replay. No generator or graph library needed.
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
constexpr int MAX_N=16, MAX_D=5;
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
    struct Step {
        int count, upto;
        int want[MAX_N];
    } step[MAX_N];
    int k;
    int required[12][5];
    Target(const Mat& rows,int k):k(k){
        if(n==12&&d==5&&k==n){
            int h[12]{};
            for(int i=0;i<k;++i){
                fill_n(required[i],5,0);
                for(auto x=rows[i];x;x&=x-1){
                    int j=first(x);
                    demand(h[j]<5,"overfull column in target");
                    ++required[i][h[j]++];
                }
            }
        }
        Grps cells;
        cells[0]=all;
        int size=1;
        for(int z=0;z<k;++z){
            auto& at=step[z];
            at.count=size;
            Grps next;
            int m=0;
            at.upto=0;
            for(int j=0;j<size;++j){
                mask_t ones=cells[j]&rows[z], zeros=cells[j]^ones;
                if(ones&&zeros&&low(ones)<zeros)
                    throw runtime_error("target columns out of lexicographic order");
                at.want[j]=pop(ones);
                if(ones)at.upto=j+1;
                if(ones)next[m++]=ones;
                if(zeros)next[m++]=zeros;
            }
            size=m;
            copy_n(next.begin(),m,cells.begin());
        }
    }

    bool dfs(const Mat& a, mask_t rem, const Grps& cells, int z) const {
        auto& at=step[z];
        mask_t tie=0;
        mask_t prev=0;
        for(mask_t r=rem;r;r&=r-1){
            auto x=a[first(r)];
            if(x==prev) continue; // interchangeable identical rows
            prev=x;
            int j=0;
            for(;j<at.upto;++j){
                int delta=pop(x&cells[j])-at.want[j];
                if(delta>0)return true;
                if(delta<0)break;
            }
            if(j==at.upto)tie|=low(r);
        }
        if(z+1==k)return false;
        while(tie){
            mask_t pick=low(tie);
            tie^=pick;
            auto x=a[first(pick)];
            Grps next;
            int m=0;
            for(int j=0;j<at.count;++j){
                mask_t ones=cells[j]&x, zeros=cells[j]^ones;
                if(ones)next[m++]=ones;
                if(zeros)next[m++]=zeros;
            }
            if(dfs(a,rem^pick,next,z+1))return true;
        }
        return false;
    }

    bool larger(const Mat& a) const {
        Grps init;
        init[0]=all;
        return dfs(a,bit(k)-1,init,0);
    }
    // Each group of columns with equal prefix height can be permuted
    // inside the remaining suffix in a hypothetical maximum. The proof
    // is in Twelve5.md. This comparison is only for full certificates.
    bool rises(const Mat& a)const{return larger(a)||some(a,all);}
    bool some(const Mat& a,mask_t subset)const{
        if(n!=12||d!=5||k!=n)return false;
        array<mask_t,6> start{};start[0]=all;
        auto seek=[&](auto&self,int i,mask_t open,const array<mask_t,6>& h)->bool{
            mask_t tie=0;
            for(mask_t r=open;r;r&=r-1){
                auto row=a[first(r)];
                int v=4;
                for(;v>=0;--v){
                    int diff=pop(h[v]&row)-required[i][v];
                    if(diff>0)return true;
                    if(diff<0)break;
                }
                if(v<0)tie|=low(r);
            }
            if(i+1==n)return false;
            for(;tie;tie&=tie-1){
                auto row=a[first(tie)];
                array<mask_t,6> q{};
                for(int v=0;v<=4;++v){
                    q[v]|=h[v]&~row;
                    q[v+1]|=h[v]&row;
                }
                if(self(self,i+1,open^low(tie),q))return true;
            }
            return false;
        };
        return seek(seek,0,subset,start);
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
        mask_t rc[MAX_N]{}, cc[MAX_N]{};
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

// Prefix test. For a fixed column pair, every row 01 must have a distinct
// earlier partner 10. A proposed injection is ruled out if a subset of its
// pairs improves the prefix, or solves the full instance. Cache by flipped
// row mask, independent of which pairing led to that subset.
struct PrefixPair {
    const Mat& a;
    const Target& goal;
    mask_t pair;
    int k;
    mask_t X=0,Y=0;
    int8_t cache[1<<(2*MAX_D)]{};
    mask_t indices[2*MAX_D];
    mask_t smallX=0,smallY=0;
    PrefixPair(const Mat& a,const Target& g,mask_t i, mask_t j):a(a),goal(g),pair(i|j),k(g.k){
        int m=0;
        for(int z=0;z<k;++z){
            auto x=a[z]&pair;
            if(x==i){smallX|=bit(m);indices[m++]=bit(z);X|=bit(z);}
            if(x==j){smallY|=bit(m);indices[m++]=bit(z);Y|=bit(z);}
        }
    }
    bool improved(mask_t pattern){
        if(pattern==(smallX|smallY))return false; // entire columns interchanged
        auto& known=cache[pattern];
        if(!known){
            Mat b=a;
            for(auto r=pattern;r;r&=r-1)b[first(indices[first(r)])]^=pair;
            known=(goal.larger(b) || (k==n && Symmetry(b).check()))?1:-1;
        }
        return known==1;
    }
    bool extend(mask_t left, mask_t right, mask_t* subsets,int count){
        if(!right)return true;
        if(count>=(1<<MAX_D))throw runtime_error("prefix width exceeds bound");
        auto y=low(right);
        for(auto xx=left&(y-1);xx;xx&=xx-1){
            auto x=low(xx);
            int i=0;
            for(;i<count;++i){
                auto pattern=subsets[i]|x|y;
                if(improved(pattern))break;
                subsets[i+count]=pattern;
            }
            if(i==count&&extend(left^x,right^y,subsets,2*count))return true;
        }
        return false;
    }
    bool survives(){
        if(!Y)return true;
        mask_t subsets[1<<MAX_D];
        subsets[0]=0;
        return extend(smallX,smallY,subsets,1);
    }
};

set<Mat> survivors;
vector<mask_t> masks;
void generate(Mat& root, int k, const Mat& heights){
    ++prefixes[k];
    if(k==n){survivors.insert(root);return;}
    mask_t full=0, forced=0, ties=0;
    for(int j=0;j<n;++j){
        if(int(heights[j])==d)full|=bit(j);
        if(int(heights[j])==d-(n-k))forced|=bit(j);
        if(j+1<n&&heights[j]==heights[j+1])ties|=bit(j);
    }
    for(mask_t x:masks){
        if(n==12&&d==5){
            if((k==1||k==2)&&x!=root[0])continue;
            if(k==d-1&&x==root[0])continue;
            if(k>=2&&root[k-1]==root[0]&&x!=root[0]&&pop(x&~root[0])>=k)continue;
            if(k==4&&root[2]==3968&&root[3]==3680&&x==3608)continue;
        }
        if((k&&x>root[k-1]) || (x&full) || ((x&forced)!=forced)
            || (x&~(x>>1)&ties))continue;
        root[k]=x;
        int len=k+1;
        Target goal(root,len);
        if(len==n)++complete;
        if(goal.larger(root))continue;
        if(len==n){
            ++canonical;
            if(Symmetry(root).check()){++sym_count;continue;}
        }
        bool ok=true;
        for(int i=n-1;i>=1&&ok;--i)for(int j=i-1;j>=0;--j){
            if(!PrefixPair(root,goal,bit(i),bit(j)).survives()){ok=false;break;}
        }
        if(!ok)continue;
        Mat updated=heights;
        for(auto r=x;r;r&=r-1)++updated[first(r)];
        generate(root,len,updated);
    }
    root[k]=0;
}


// Move verification uses *all* permutations, with no restriction on the
// relative ordering of partners. Outcomes are keyed by both masks of
// flipped rows. Enumerating all nonempty proper subsets also handles the
// case where only the complement matches a stored earlier matrix.
bool validate_move(const Mat& a, mask_t pair, const Target& goal, const set<Mat>& earlier){
    mask_t x=low(pair),y=pair^x;
    int X[MAX_D],Y[MAX_D];
    int h=0,j=0;
    for(int r=0;r<n;++r){
        if((a[r]&pair)==x)X[h++]=r;
        if((a[r]&pair)==y)Y[j++]=r;
    }
    if(h!=j||h<2)return false;
    int8_t cache[1<<(2*MAX_D)]{};
    int order[MAX_D];
    for(int i=0;i<h;++i)order[i]=i;
    do{
        ++seen_perms;
        bool found=false;
        for(mask_t u=1;u+1<bit(h);++u){
            mask_t v=0;
            for(auto r=u;r;r&=r-1)v |= bit(order[first(r)]);
            auto& known=cache[(u<<h)|v];
            if(!known){
                Mat b=a;
                for(auto r=u;r;r&=r-1)b[X[first(r)]]^=pair;
                for(auto r=v;r;r&=r-1)b[Y[first(r)]]^=pair;
                sort(b.begin(),b.begin()+n,greater<mask_t>());
                known=(earlier.count(b)||goal.rises(b)||Symmetry(b).check())?1:-1;
            }
            if(known==1){found=true;break;}
        }
        if(!found)return false;
    }while(next_permutation(order,order+h));
    return true;
}
pair<Mat,int> read_line(const string& line){
    istringstream row(line);
    Mat a{},heights{};
    int last;
    for(int i=0;i<n;++i){
        int w;
        demand(bool(row>>w)&&w>0&&w<=int(all)&&pop(w)==d,"bad row");
        a[i]=w;
        demand(!i||a[i]<=a[i-1],"rows not sorted");
        for(auto r=a[i];r;r&=r-1)++heights[first(r)];
    }
    for(int i=0;i<n;++i)demand(int(heights[i])==d,"bad column");
    string extra;
    demand(bool(row>>last)&&!(row>>extra),"bad line ending");
    return {a,last};
}
#include "coupled5.inc"
int main(int argc,char**argv){
    try{
        demand(argc==4||argc==5,"usage: decoder 12 5 certificate [remaining.txt] | --enumerate");
        n=stoi(argv[1]); d=stoi(argv[2]);
        demand(n==12&&d==5,"only n = 12 and d = 5");
        all=bit(n)-1;
        for(auto v=all;v;--v)if(pop(v)==d)masks.push_back(v);
        Mat root{},zero{};
        generate(root,0,zero);
        cout<<"n="<<n<<" d="<<d<<" final="<<complete<<" canonical="<<canonical
            <<" symmetric="<<sym_count<<" roots="<<survivors.size()<<endl;
        auto original=survivors.size();
        if(string(argv[3])=="--enumerate"){
            for(auto& a:survivors){
                for(int i=0;i<n;++i)cout<<a[i]<<" ";
                cout<<-1<<"\n";
            }
            return 0;
        }
        ifstream input(argv[3]);
        demand(bool(input),"cannot open certificate");
        string line;
        int line_number=0;
        while(getline(input,line)){
            ++line_number;
            auto [R,t]=read_line(line);
            demand(survivors.erase(R)==1,"unknown or duplicate root at "+to_string(line_number));
            demand(t>0,"empty strategy at "+to_string(line_number));
            Target goal(R,n);
            set<Mat> earlier;
            for(int j=0;j<t;++j){
                demand(bool(getline(input,line)),"truncated proof");
                ++line_number;
                auto [state,pair]=read_line(line);
                if(pair<0){
                    demand(pair>=-1000000,"invalid clause count");
                    Simultaneous().verify(input,line_number,-pair,state,goal,earlier);
                }else{
                    demand(pair>0&&pair<=int(all)&&pop(pair)==2,"bad column mask");
                    demand(validate_move(state,pair,goal,earlier),"unproved pairing at "+to_string(line_number));
                }
                earlier.insert(state);
                ++seen_moves;
            }
            demand(earlier.count(R),"root absent from its strategy");
        }
        demand(input.eof(),"input error");
        if(argc==5){
            ifstream unresolved(argv[4]);
            demand(bool(unresolved),"missing file of unresolved cases");
            set<Mat> supplied;
            while(getline(unresolved,line)){
                auto root=read_line(line+" -1").first;
                demand(supplied.insert(root).second,"duplicate unresolved root");
            }
            demand(unresolved.eof(),"error reading unresolved cases");
            demand(supplied==survivors,"residual list mismatch");
        }else demand(survivors.empty(),"missing roots: "+to_string(survivors.size()));
        if(total_joint){
            cout<<"joint="<<total_joint<<" clauses="<<total_clauses<<" domains="<<total_variables<<" pairings="<<total_pairings<<" visits="<<branch_visits;
            for(int i=1;i<=n/2;++i)if(arity[i])cout<<" arity_"<<i<<"="<<arity[i];
            if(conditional_witnesses)cout<<" conditional="<<conditional_witnesses<<" exits="<<conditional_exits;
            cout<<"\n";
        }
        if(double_witnesses)cout<<"double="<<double_witnesses<<endl;
        if(projections)cout<<"partial_clauses="<<projections<<endl;
        if(wide_witnesses)cout<<"wide_double="<<wide_witnesses<<endl;
        cout<<"moves="<<seen_moves<<" serial_bijections="<<seen_perms<<" verified="<<(original-survivors.size())
            <<" unresolved="<<survivors.size()<<(survivors.empty()?" PASS":" PARTIAL")<<endl;
        return 0;
    }catch(const exception& e){cerr<<"FAIL "<<e.what()<<"\n";return 1;}
}

