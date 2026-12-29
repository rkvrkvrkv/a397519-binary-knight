// Exact support test for minimal deficient families of at least five large
// domains on the ternary cube. Run without arguments and without input files.
// g++ -std=c++17 -O3 -march=native support333.cpp -o support333
// The code uses masks with bit x+3*y+9*z for the corresponding word.
#include <bits/stdc++.h>
using namespace std;
using i64=long long;
constexpr int n=27,N=1<<n,M=N-1;
inline int pc(int m){return __builtin_popcount(unsigned(m));}
int bit(int m){return __builtin_ctz(unsigned(m));}
int base[3]={1,3,9};
int lab(int t,int j){return t/base[j]%3;}
// A permutation is tabulated separately on three nine-bit blocks.
struct Perm{
 int m[3][512];
 int operator()(int a)const{return m[0][a&511]|m[1][(a>>9)&511]|m[2][a>>18];}
} perm[1296];
int nperm;
int pt[n][7];
void init(){
 for(int i=0;i<n;i++){
  pt[i][0]=1;
  for(int j=0;j<3;j++)for(int k=1;k<=2;k++)pt[i][2*j+k]=lab(i,j)==k;
 }
 vector<array<int,3>> per;
 array<int,3> p{0,1,2};do{per.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(auto x:per)for(auto y:per)for(auto z:per)for(auto q:per){
  auto &g=perm[nperm++];
  for(int i=0;i<n;i++){
   int v=x[lab(i,q[0])]+3*y[lab(i,q[1])]+9*z[lab(i,q[2])];
   g.m[i/9][1<<(i%9)]=1<<v;
  }
  for(auto&r:g.m)for(int j=1;j<512;j++)r[j]=r[j&(j-1)]|r[j&-j];
 }
}
int det(int rows,int cols=127){
 if(!cols)return 1;int k=bit(cols),v=0,s=1;
 for(int c=rows;c;c&=c-1){
  if(pt[bit(c)][k])v+=s*det(rows^(c&-c),cols&(cols-1));s=-s;
 }
 return v;
}
bitset<N> span33,highUsed;
vector<int> reps,weights;
int minor33[7];
// Scan in increasing mask order. All one-point deletions are earlier.
// The complementary-minor bounds are also computed here.
void domains(){
 i64 bases=0,large=0;
 for(int i=1;i<N;i++){
  int k=pc(i);
  if(k==6)for(int c=1;c<=6;c++)minor33[c]=max(minor33[c],abs(det(i,127^(1<<c))));
  if(k==7&&det(i)){span33.set(i);bases++;}
  else if(k>7){
   for(int t=i;t;t&=t-1)if(span33[i^(t&-t)]){
    span33.set(i);large++;
    if(!highUsed[i]){
     int ct=0;
     for(auto&g:perm){int a=g(i);if(!highUsed[a])highUsed.set(a),ct++;}
     weights.push_back(ct);reps.push_back(i);
    }
    break;
   }
  }
 }
 highUsed.reset();
 cout<<"minor";for(int i=1;i<7;i++)cout<<" "<<minor33[i];cout<<endl;
 cout<<"basis "<<bases<<" large "<<large<<" reps "<<reps.size()<<" CPU "<<clock()*1e-6<<endl;
}
int size33(int z){
 if(!z)return 0;
 int k=1;
 for(int j=0;j<3;j++){
  int a=0;for(int t=z;t;t&=t-1)a|=1<<lab(bit(t),j);
  if(a==7)return -1;k*=pc(a);
 }
 return k;
}
vector<pair<int,int>> comps;
// List the sorted comparison cuts, then expand all relabelings.
// A comparison is (strict upper set, strict lower set).
void comparisons(){
 int b=7*(*max_element(minor33+1,minor33+7));
 if(3*b>=100)throw logic_error("level array too short");
 vector<array<int,3>> W;for(int i=0;i<=b;i++)for(int j=i;j<=b;j++)W.push_back({0,i,j});
 set<pair<int,int>> cases;
 for(int i=0;i<(int)W.size();i++)for(int j=i;j<(int)W.size();j++)for(int k=j;k<(int)W.size();k++){
  int lev[100]={};for(int t=0;t<n;t++)lev[W[i][t%3]+W[j][t/3%3]+W[k][t/9]]|=1<<t;
  int L=0;for(int m=0;m<=3*b;m++)if(lev[m]){
   int H=M^L^lev[m];if(pc(H)<=19&&size33(lev[m])==pc(lev[m]))cases.insert({H,L});
   L|=lev[m];if(pc(L)>19)break;
   if(pc(H)<=19)cases.insert({H,L});
  }
 }
 cout<<"sorted "<<cases.size()<<endl;
 comps.reserve(cases.size()*1296);
 for(auto [a,b]:cases)for(auto &g:perm)comps.emplace_back(g(a),g(b));
 sort(comps.begin(),comps.end());comps.erase(unique(comps.begin(),comps.end()),comps.end());
 cout<<"comps "<<comps.size()<<" CPU "<<clock()*1e-6<<endl;
 for(auto [a,b]:comps)highUsed.set(a);
}
bitset<N> saved33;
// By this stage span33 has been replaced with the surviving masks.
// For a given upper set h the other domain is t plus a nonempty subset of h.
void neighbors(int A,vector<int>&out){
 out.clear();
 int m=M^A;
 for(int h=m;h;h=(h-1)&m)if(highUsed[h]){
   auto it=lower_bound(comps.begin(),comps.end(),make_pair(h,0));
   for(;it!=comps.end()&&it->first==h;++it){
     int t=A&~it->second;
     if(pc(h|t)<8)continue;
     for(int u=h;u;u=(u-1)&h){
       int b=u|t;if(pc(b)<8||!span33[b]||saved33[b])continue;
       out.push_back(b);saved33.set(b);
     }
   }
 }
 for(int b:out)saved33.reset(b);
}
bitset<N> prev33,now33;
// Keep A only if all removable words and at least eight words in
// total can be shared with the currently surviving neighboring domains.
// The initial check can use the largest possible neighbor h|t.
int cover(int A,bool first){
 int dep=0;for(int b=A;b;b&=b-1)if(span33[A^(b&-b)])dep|=b&-b;
 int m=M^A,used=0;
 for(int h=m;h;h=(h-1)&m)if(highUsed[h]){
   auto it=lower_bound(comps.begin(),comps.end(),make_pair(h,0));
   for(;it!=comps.end()&&it->first==h;++it){
     int t=A&~it->second;
     if(!(t&~used)||pc(h|t)<8||!span33[h|t])continue;
     if(first||prev33[h|t])used|=t;
     else for(int u=h;u;u=(u-1)&h)if(prev33[u|t]){used|=t;break;}
     if(pc(used)>=8&&!(dep&~used))return used;
   }
 }
 return 0;
}
void reduce333(){
 init();domains();comparisons();
 int last=0;
 for(int k=0;;k++){
   now33.reset();int n=0;int sz[28]={};i64 count=0;
   for(int j=0;j<(int)reps.size();j++){
      int a=reps[j];if((!k||prev33[a])&&pc(cover(a,!k))>=8){
         for(auto &g:perm)now33.set(g(a));sz[pc(a)]++;n++;count+=weights[j];
      }
   }
   cout<<k<<" n="<<n<<" count="<<count<<" CPU="<<clock()*1e-6<<endl;
   cout<<"sizes";for(int i=8;i<=27;i++)if(sz[i])cout<<" "<<i<<"="<<sz[i];cout<<endl;
   if(n==last)break;
   last=n;prev33=now33;
 }
}
vector<int> active,weight;
vector<int> adj[1500];
int dep[1500];
void build(){
 for(int i=0;i<(int)reps.size();i++)if(now33[reps[i]]){
   int c=active.size();if(c>=1500)throw logic_error("orbit array too short");active.push_back(reps[i]);weight.push_back(weights[i]);
   int a=reps[i];
   for(int t=a;t;t&=t-1)if(span33[a^(t&-t)])dep[c]|=t&-t;
 }
 span33=now33;
 i64 num=0,total=0;
 for(int j=0;j<(int)active.size();j++){
   int a=active[j];neighbors(a,adj[j]);
   i64 k=adj[j].size();num+=k;total+=k*weight[j];
 }
 if(total%2)throw logic_error("edge parity");
 cout<<"representative neighbors "<<num<<" edges "<<total/2<<" CPU "<<clock()*1e-6<<endl;
}
// Sparse mask location with rank before each 64-bit block.
using uint64=unsigned long long;
uint64 marked[N/64];int prefix[N/64];
vector<unsigned> ids;
int idx(int a){
 unsigned i=a>>6;
 return prefix[i]+__builtin_popcountll(marked[i]&((1ULL<<(a&63))-1));
}
void prepare(){
 for(int a:active)for(auto&h:perm){
    int t=h(a);marked[t>>6]|=1ULL<<(t&63);
 }
 int m=0;
 for(int i=0;i<N/64;i++){prefix[i]=m;m+=__builtin_popcountll(marked[i]);}
 ids.resize(m);
 for(int i=0;i<(int)active.size();i++)for(int h=0;h<1296;h++)
    ids[idx(perm[h](active[i]))]=i*2048+h;
 for(int i=0;i<(int)active.size();i++)for(int b:adj[i]){
    int v=ids[idx(b)];if(perm[v&2047](active[v>>11])!=b)throw logic_error("mask index");
 }
 cout<<"mask index "<<m<<" CPU "<<clock()*1e-6<<endl;
}
inline unsigned id(int a){return ids[idx(a)];}
inline int cls(int a){return id(a)>>11;}
inline const Perm& to(int a){return perm[id(a)&2047];}
inline int required(int a){return to(a)(dep[cls(a)]);}


int inverse[1296];
int pos[1500];
int choices[5];
vector<int> stack333[5];
i64 calls[5];
int completed=0,top=0,maxdepth=4;
// Assign a total order to orbits by the representative degree, then index.
void order(){
 vector<pair<int,int>>q;
 for(int k=0;k<1296;k++){
   int v=perm[k](1),w=perm[k](1<<13);
   inverse[k]=-1;
   for(int r=0;r<1296;r++)if(perm[r](v)==1&&perm[r](w)==(1<<13)){
      bool ok=true;for(int i=0;i<27;i++)if(perm[r](perm[k](1<<i))!=(1<<i)){ok=false;break;}
      if(ok){inverse[k]=r;break;}
   }
   if(inverse[k]<0)throw logic_error("no inverse");
 }
 for(int j=0;j<(int)active.size();j++){
   auto &s=adj[j];
   sort(s.begin(),s.end());
   q.emplace_back(s.size(),j);
 }
 sort(q.begin(),q.end());
 for(int i=0;i<(int)q.size();i++)pos[q[i].second]=i;
}
// Intersect S with the neighbors of b, using either binary search
// in the representative list or a forward map and a bitset test.
void intersect(const vector<int>& S,int b,vector<int>& T){
 T.clear();
 int g=id(b);
 auto& P=perm[g&2047];auto &inv=perm[inverse[g&2047]];
 auto& L=adj[g>>11];
 if(S.size()*35<L.size()){
    for(int c:S)if(binary_search(L.begin(),L.end(),inv(c)))T.push_back(c);
 }else{
    for(int x:L){int c=P(x);if(saved33[c])T.push_back(c);}
 }
}
// A node has d chosen domains and a set S of all common candidates.
// A surviving family of size at least five must extend the node using a
// candidate containing at least one word in the computed mask need.
// Reaching d=4 with viable support and room for a fifth is treated as
// failure. No assumption about the maximal family size is necessary.
bool dfs(int d){
 calls[d]++;top=max(top,d);
 auto &S=stack333[d];
 if(d+S.size()<5)return false;
 int avail=0,need=0,ct[27]={};int sum=0;
 for(int j=0;j<d;j++){
   int a=choices[j];sum|=a;
 }
 for(int b:S){
    avail|=b;
    for(int t=b&sum;t;t&=t-1)ct[bit(t)]++;
 }
 int least=INT_MAX;
 for(int j=0;j<d;j++){
   int a=choices[j],others=0;for(int k=0;k<d;k++)if(j!=k)others|=choices[k];
   int pending=required(a)&~others;
   if((pending&~avail)||pc(a&(avail|others))<8)return false;
   for(int t=pending;t;t&=t-1)if(ct[bit(t)]<least){
      least=ct[bit(t)];need=t&-t;
   }
   int miss=8-pc(a&others);
   if(miss>0){
      int free=a&avail&~others;
      // At least one of the least-populated m−miss+1 words must be covered.
      for(int l=1;l<miss;l++){
          int best=bit(free);for(int t=free;t;t&=t-1)if(ct[bit(t)]>ct[best])best=bit(t);
          free^=1<<best;
      }
      int w=0;for(int t=free;t;t&=t-1)w+=ct[bit(t)];
      if(w<least)least=w,need=free;
   }
 }
 if(d>=maxdepth){
   if(completed<10){
      cout<<"witness "<<d;for(int i=0;i<d;i++)cout<<" "<<choices[i];cout<<" need "<<need<<" candidates "<<S.size()<<endl;
   }
   completed++;return true;
 }
 if(!need)need=M;

 auto& T=stack333[d+1];
 // Restore the current candidate bits before each further intersection.
 for(int b:S)saved33.set(b);
 for(int b:S)if(b&need){
    choices[d]=b;intersect(S,b,T);
    if(d+1+T.size()<5)continue;
    for(int c:S)saved33.reset(c);
    if(dfs(d+1))return true;
    for(int c:S)saved33.set(c);
 }
 for(int b:S)saved33.reset(b);
 return false;
}
void run(){
 vector<int>q(active.size());iota(q.begin(),q.end(),0);
 sort(q.begin(),q.end(),[](int a,int b){return pos[a]<pos[b];});
 for(int m=0;m<(int)q.size();m++){
    int i=q[m];
    choices[0]=active[i];
    auto &S=stack333[1];S.clear();
    for(int b:adj[i])if(pos[cls(b)]>=m)S.push_back(b);
    if(dfs(1))return;
    if(m%100==99||m+1==(int)q.size()){
       cout<<"visited "<<m+1<<" depth "<<top<<" calls";
       for(int d=1;d<=top;d++)cout<<" "<<calls[d];
       cout<<" CPU "<<clock()*1e-6<<endl;
    }
 }
}
int main(){
 reduce333();build();prepare();order();run();
 if(completed)return 1;
 cout<<"PASS"<<endl;
}
