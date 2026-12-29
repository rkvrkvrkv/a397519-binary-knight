// Verification of the large-domain lemma for the (2,3,4) profile.
// C++17, single thread, integer arithmetic, no external libraries.
// Example: c++ -std=c++17 -O3 prism.cpp -o prism && ./prism
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <cstdlib>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using Count = int64_t;
using Vector = array<int,7>;
constexpr int n=24,N=1<<n,all=N-1;
using Bits=bitset<N>;
inline int sizeOf(int a){return __builtin_popcount(unsigned(a));}
inline int firstBit(int a){return __builtin_ctz(unsigned(a));}
Vector word[n];
int x(int t){return t%2;}
int y(int t){return (t/2)%3;}
int z(int t){return t/6;}

// Act on a mask by the 2! 3! 4! relabelings.
// Two tables indexed by 12-bit halves keep each permutation fast.
struct Relabel {
    int lo[4096],hi[4096];
    int operator()(int a) const {return lo[a&4095]|hi[a>>12];}
};
Relabel group[288];
void setup() {
    for(int t=0;t<n;t++)word[t]={1,x(t),y(t)==1,y(t)==2,z(t)==1,z(t)==2,z(t)==3};
    int k=0;
    for(int p=0;p<2;p++){
        array<int,3> q{0,1,2};
        do{
            array<int,4> r{0,1,2,3};
            do{
                auto& g=group[k++];
                auto map=[&](int t){return (p^x(t))+2*q[y(t)]+6*r[z(t)];};
                for(int a=1;a<4096;a++){
                    int t=firstBit(a);
                    g.lo[a]=g.lo[a&(a-1)]|(1<<map(t));
                    g.hi[a]=g.hi[a&(a-1)]|(1<<map(t+12));
                }
            }while(next_permutation(r.begin(),r.end()));
        }while(next_permutation(q.begin(),q.end()));
    }
    if(k!=288)throw logic_error("group");
}

// Determinants use expansion along the first remaining column.
int determinant(int rows,int columns) {
    if(!columns)return 1;
    int j=firstBit(columns),total=0,sign=1;
    for(int t=rows;t;t&=t-1){
        if(word[firstBit(t)][j]) total+=sign*determinant(rows^(t&-t),columns&(columns-1));
        sign=-sign;
    }
    return total;
}
Bits spans;
vector<int> reps,weight;
struct Index { uint16_t orbit,how; } indexOf[N];
int cls(int a){return indexOf[a].orbit;}
int maxMinor[7];
void domains() {
    int bases=0,total=0;
    // A set spans iff it has seven independent rows.
    for(int a=1;a<N;a++){
        int k=sizeOf(a);
        if(k==6) for(int j=1;j<7;j++)
            maxMinor[j]=max(maxMinor[j],abs(determinant(a,127^(1<<j))));
        if(k==7&&determinant(a,127)!=0){spans.set(a);++bases;}
        if(k>7&&k<=22) {
            for(int t=a;t;t&=t-1) if(spans[a^(t&-t)]){
                spans.set(a);
                ++total;
                break;
            }
        }
    }
    static Bits taken;
    for(int a=all;a>0;a--) if(spans[a]&&sizeOf(a)>=8&&!taken[a]){
        int i=int(reps.size()),cnt=0;
        if(i>=65536)throw logic_error("orbit bound");
        reps.push_back(a);
        for(int j=0;j<288;j++){
            int b=group[j](a);
            if(!taken[b]){
                indexOf[b]={uint16_t(i),uint16_t(j)};
                taken.set(b);++cnt;
            }
        }
        weight.push_back(cnt);
    }
    if(taken.count()!=size_t(total))throw logic_error("orbits");
    cout<<"absolute minor bounds";
    for(int j=1;j<7;j++)cout<<" "<<maxMinor[j];
    cout<<"\nbases "<<bases<<" spanning large masks "<<total<<" orbits "<<reps.size()<<endl;
}

// Four distinct points inside 1 x 2 x 3 are affinely dependent iff
// they form a 2 by 2 rectangle.
int productSize(int a) {
    if(!a)return 0;
    int X=0,Y=0,Z=0;
    for(int b=a;b;b&=b-1){
        int t=firstBit(b);
        X|=1<<x(t);Y|=1<<y(t);Z|=1<<z(t);
    }
    if(X==3||Y==7||Z==15)return -1;
    return sizeOf(Y)*sizeOf(Z);
}
int rankOf(int a){
    int k=sizeOf(a);
    if(k<4)return k;
    if(k==4&&productSize(a)==4)return 3;
    return 4;
}

// Enumerate all sorted coefficient tables using Cramer's rule.
// In each table test both thresholds on a level and thresholds
// between successive levels.
vector<pair<int,int>> cuts;
Bits hasCut;
void comparisons(){
    int bx=7*maxMinor[1],by=7*max(maxMinor[2],maxMinor[3]);
    int bz=7*max({maxMinor[4],maxMinor[5],maxMinor[6]});
    set<pair<int,int>> found;
    for(int a=0;a<=bx;a++)
    for(int b=0;b<=by;b++)for(int c=b;c<=by;c++)
    for(int d=0;d<=bz;d++)for(int e=d;e<=bz;e++)for(int f=e;f<=bz;f++){
        int Y[]={0,b,c},Z[]={0,d,e,f};
        vector<int> layer(a+c+f+1);
        for(int t=0;t<n;t++)layer[x(t)*a+Y[y(t)]+Z[z(t)]]|=1<<t;
        int low=0;
        for(int equal:layer)if(equal){
            int high=all^low^equal;
            if(sizeOf(high)<=16&&sizeOf(low)<=16&&productSize(equal)==sizeOf(equal))
                found.emplace(high,low);
            low|=equal;
            if(sizeOf(high)<=16&&sizeOf(low)<=16)found.emplace(high,low);
            if(sizeOf(low)>16)break;
        }
    }
    for(auto [h,l]:found)for(const auto& g:group)cuts.emplace_back(g(h),g(l));
    sort(cuts.begin(),cuts.end());
    cuts.erase(unique(cuts.begin(),cuts.end()),cuts.end());
    // The first component is the strict upper set.
    for(auto [h,l]:cuts)hasCut.set(h);
    cout<<"sorted comparisons "<<found.size()<<" ordered comparisons "<<cuts.size()<<endl;
}

// Store actual masks. A membership set suppresses duplication by cuts.
vector<vector<int>> nextMasks;
vector<int> order;
inline bool earlier(int a,int b) {
    int i=cls(a),j=cls(b);
    return i==j ? a>b : order[i]<order[j];
}
void adjacency(){
    int m=int(reps.size());
    nextMasks.resize(m);
    vector<pair<int,int>> degrees;
    Count byRank[5]={},nLists=0;
    static Bits seen;
    auto build=[&](int i,bool store){
        int a=reps[i],outside=all^a;
        vector<int> out;
        for(int high=outside;high;high=(high-1)&outside){
            if(!hasCut[high])continue;
            auto pos=lower_bound(cuts.begin(),cuts.end(),make_pair(high,0));
            for(;pos!=cuts.end()&&pos->first==high;++pos){
                int tie=a&~pos->second;
                if(sizeOf(high|tie)<8)continue;
                for(int r=high;r;r=(r-1)&high){
                    int b=r|tie;
                    if(sizeOf(b)>=8&&spans[b]&&!seen[b]){
                        seen.set(b);
                        out.push_back(b);
                        if(!store)byRank[rankOf(tie)]+=weight[i];
                        else if(order[cls(b)]>=order[i])nextMasks[i].push_back(b);
                    }
                }
            }
        }
        for(int b:out)seen.reset(b);
        if(!store){
            degrees.emplace_back(int(out.size()),i);
            nLists+=out.size();
        }else nextMasks[i].shrink_to_fit();
    };
    for(int i=0;i<m;i++)build(i,false);
    cout<<"raw representative neighbors "<<nLists<<"\nunordered edges by rank";
    for(auto h:byRank){if(h%2)throw logic_error("edge count");cout<<" "<<h/2;}
    cout<<endl;
    sort(degrees.begin(),degrees.end());
    order.resize(m);
    for(int i=0;i<m;i++)order[degrees[i].second]=i;
    Count kept=0;
    for(int i=0;i<m;i++){
        build(i,true);
        kept+=nextMasks[i].size();
    }
    cout<<"kept representative neighbors "<<kept<<endl;
}

// Enumerate increasing cliques anchored at each representative. Keep
// equal-orbit edges in their entirety until the raw order is known.
Count triangles[13],quads[25],fives;
int max3=0,max4=0;
Bits rootNeighbors,common;
void visit(int i){
    int a=reps[i];
    const auto& S=nextMasks[i];
    for(int b:S)rootNeighbors.set(b);
    vector<int> C,D;
    for(int b:S){
        int r=rankOf(a&b);
        const auto& perm=group[indexOf[b].how];
        C.clear();
        for(int m:nextMasks[cls(b)]){
            int c=perm(m);
            if(rootNeighbors[c]&&earlier(b,c)) C.push_back(c);
        }
        if(C.empty())continue;
        for(int c:C)common.set(c);
        for(int c:C){
            int r3=r+rankOf(a&c)+rankOf(b&c);
            ++triangles[r3]; max3=max(max3,r3);
            if(C.size()==1)continue;
            D.clear();
            const auto& q=group[indexOf[c].how];
            for(int m:nextMasks[cls(c)]){
                int d=q(m);
                if(common[d]&&earlier(c,d)){
                    int r4=r3+rankOf(a&d)+rankOf(b&d)+rankOf(c&d);
                    ++quads[r4]; max4=max(max4,r4);
                    D.push_back(d);
                }
            }
            if(D.size()>1)for(int d:D){
                const auto& h=group[indexOf[d].how];
                for(int m:nextMasks[cls(d)]){
                    int e=h(m);
                    if(common[e]&&earlier(d,e)&&find(D.begin(),D.end(),e)!=D.end())
                        ++fives;
                }
            }
        }
        for(int c:C)common.reset(c);
    }
    for(int b:S)rootNeighbors.reset(b);
}
int main(int argc,char** argv){
    int start=argc>1?atoi(argv[1]):0;
    int stop=argc>2?atoi(argv[2]):65536;
    setup();
    domains();
    comparisons();
    adjacency();
    for(int i=start;i<int(reps.size())&&i<stop;i++){
        visit(i);
        if((i+1)%500==0){
            cout<<"processed "<<start<<" to "<<i<<" maxima "<<max3<<" "<<max4<<" five-cliques "<<fives<<endl;
        }
    }
    cout<<"visits by score, triples";
    for(auto t:triangles)cout<<" "<<t;
    cout<<"\nvisits by score, quadruples";
    for(auto t:quads)cout<<" "<<t;
    cout<<"\nmaxima "<<max3<<" "<<max4<<" five-cliques "<<fives<<endl;
    if(max3>9||max4>15||fives)return 1;
    if(start==0&&stop>=int(reps.size()))cout<<"PASS"<<endl;
    else cout<<"partial check "<<start<<" through "<<min(int(reps.size()),stop)-1<<endl;
}
