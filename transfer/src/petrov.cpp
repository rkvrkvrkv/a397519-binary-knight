// Exhaustive adversarial switch argument for Petrov's disjoint exchanges.
// Standalone. c++ -O3 -std=c++17 petrov.cpp -o petrov. See README for the two modes.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#include <unordered_map>
#include <stdexcept>
#include <sstream>
using namespace std;
using U=unsigned;
constexpr int MAXSIDE=15;
using M=array<uint16_t,MAXSIDE>;
int n,d; U allmask;
int wt(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
M read6(const string &s){
 if(s.size()!=size_t(1+((2*n)*(2*n-1)/2+5)/6)||s[0]-63!=2*n)throw runtime_error("order");
 M p{},q{};int k=0;
 for(int j=1;j<2*n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1){
  if(i>=n||j<n)throw runtime_error("not bipartite");
  p[j-n]|=1u<<i;q[i]|=1u<<(j-n);
 }
 for(int i=0;i<n;i++) if(wt(p[i])!=d||wt(q[i])!=d)throw runtime_error("degree");
 return p;
}
// Hashes are only filters. A collision ALWAYS goes to an exact isomorphism test.
using L=uint64_t;
struct Profile{ L sig[MAXSIDE]{}; L key=0; };
L mix(L a){
 a ^= a>>30;a*=0xbf58476d1ce4e5b9ULL;
 a ^= a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);
}
Profile profile(const M &p){
 L x[MAXSIDE]={};unsigned char a[MAXSIDE][MAXSIDE];
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int z=wt(p[i]&p[j]);a[i][j]=a[j][i]=z;
  x[i]+=1ULL<<(z*4);x[j]+=1ULL<<(z*4);
 }
 Profile h;
 for(int i=0;i<n;i++)x[i]=mix(x[i]);
 for(int i=0;i<n;i++){
  L z=x[i];for(int j=0;j<n;j++)if(i!=j)z+=x[j]*(0x9E3779B185EBCA87ULL>>(a[i][j]*5));
  h.sig[i]=mix(z);h.key+=h.sig[i];
 }
 return h;
}
// For a partial bijection of columns, corresponding patterns of row bits must
// have equal multiplicities. Split every current class by the next column.
// At a leaf any permutation within matching row classes is allowed.
struct Parts{M a,b;int k;};
// The constructive solver also reads the successful bijections.
int imageCol[16],assigned[16];
struct Iso{
 const M &p,&q;
 M cand{}; int ord[MAXSIDE]{}; bool counting;
 L explore(int i,U unused,const Parts& t){
  if(i==n){
   L z=1;if(counting)for(int j=0;j<t.k;j++)for(int w=wt(t.a[j]);w>1;--w)z*=w;
   return z;
  }
  int x=ord[i];L z=0;
  U choices=cand[x]&unused;
  while(choices){
   int y=lb(choices);choices&=choices-1;
   int mult=1;
   for(U r=choices;r;r&=r-1)if(q[lb(r)]==q[y]){choices^=r&-r;mult++;}
   Parts v;v.k=0;bool ok=true;
   for(int h=0;h<t.k;h++){
    U a=t.a[h],b=t.b[h],u=a&p[x],w=b&q[y];
    if(wt(u)!=wt(w)){ok=false;break;}
    if(u){v.a[v.k]=u;v.b[v.k++]=w;}
    if(a^u){v.a[v.k]=a^u;v.b[v.k++]=b^w;}
   }
   if(!ok)continue;
   if(!counting)imageCol[x]=y;
   L cnt=explore(i+1,unused^(1u<<y),v);
   if(cnt&&!counting)return 1;
   z+=cnt*mult;
  }
  return z;
 }
 L solve(const Profile &h,const Profile &g,bool count){
  counting=count;
  for(int i=0;i<n;i++){
   ord[i]=i;
   for(int j=0;j<n;j++)if(h.sig[i]==g.sig[j])cand[i]|=1u<<j;
   if(!cand[i])return 0;
  }
  sort(ord,ord+n,[&](int i,int j){return wt(cand[i])<wt(cand[j]);});
  Parts start;start.k=1;start.a[0]=start.b[0]=allmask;
  return explore(0,allmask,start);
 }
};
// Try a bijection from column indices to row indices giving a symmetric matrix.
// cand[j] is the set of allowable rows to match with column j.
bool symmetric(const M&p,U rem,const M &cand){
 if(!rem)return true;
 int i=lb(rem);
 for(U a=rem;a;a&=a-1)if(wt(cand[lb(a)])<wt(cand[i]))i=lb(a);
 U others=rem^(1u<<i);
 for(U a=cand[i];a;a&=a-1){
  U f=a&-a;M next=cand;bool ok=true;
  for(U b=others;b;b&=b-1){
   int j=lb(b);U allow=(p[j]&f)?p[i]:~p[i];
   next[j]&=allow&~f;if(!next[j]){ok=false;break;}
  }
  assigned[i]=lb(f);
  if(ok&&symmetric(p,others,next))return true;
 }
 return false;
}
vector<M> rep;
vector<Profile> sigs;
vector<int> level,linkto;
unordered_map<L,int> first;
long long queries=0;
int lookup(const M& p){
 Profile h=profile(p);auto f=first.find(h.key);
 if(f==first.end())return -1;
 for(int id=f->second;id>=0;id=linkto[id]){
  if(Iso{p,rep[id]}.solve(h,sigs[id],false))return id;
 }
 return -1;
}
bool wins(const M &p,int i,int j,int round){
 // Every bijection of the two differences must offer a legal subexchange.
 U a=p[i]&~p[j],b=p[j]&~p[i];int s=wt(a);
 if(s<2)return false;
 int u[16],v[16];
 for(int t=0;t<s;t++){u[t]=a&-a;v[t]=b&-b;a&=a-1;b&=b-1;}
 // An exchange and its complement differ by exchanging the two columns.
 // Start with singleton moves to keep the computation small.
 int memo[16][16]={};
 auto good=[&](U z){
  M q=p;q[i]^=z;q[j]^=z;queries++;
  int id=lookup(q);return id>=0 && level[id]>=0 && level[id]<round;
 };
 do{
  bool found=false;
  for(int t=0;t<s&&!found;++t){
   int &m=memo[t][lb(v[t])];
   if(!m)m=good(u[t]|v[t])?1:-1;
   found=m==1;
  }
  for(int w=1;w<(1<<(s-1))&&!found;++w){
   if(wt(w)<=1||wt(w)==s-1)continue;
   U z=0;for(int t=0;t<s;t++)if((w>>t)&1)z|=u[t]|v[t];
   found=good(z);
  }
  if(!found)return false;
 }while(next_permutation(v,v+s));
 return true;
}
int main(int argc,char** argv){
 if(argc!=5){cerr<<"petrov n d [build|verify] input\n";return 2;}
 n=stoi(argv[1]);d=stoi(argv[2]);if(n<2||n>12||2*d>n||d<1)return 3;
 allmask=(1u<<n)-1;bool build=string(argv[3])=="build";
 if(!build&&string(argv[3])!="verify")return 4;
 ifstream input(argv[4]);if(!input)return 5;
 string s,line; M full{};full.fill(allmask);
 map<L,long long> orders;vector<string> names;long long sym=0;
 int sum=0;
 while(getline(input,line)){
  istringstream row(line);if(!(row>>s))throw runtime_error("empty row");
  M p=read6(s);
  if(lookup(p)>=0)throw runtime_error("duplicate class");
  Profile h=profile(p);
  L aut=Iso{p,p}.solve(h,h,true);if(!aut)throw runtime_error("zero order");
  orders[aut]++;
  int id=int(rep.size()),r=-1;
  if(build){
   names.push_back(s);
   if(symmetric(p,allmask,full)){r=0;sym++;cout<<s<<" -1 -1\n";sum++;}
  }else{
   int i,j;if(!(row>>i>>j))throw runtime_error("missing witness");
   if(i==-1&&j==-1){
    if(!symmetric(p,allmask,full))throw runtime_error("asymmetric");
    sym++;
   }else if(j<0||i<=j||i>=n||!wins(p,i,j,id+1))throw runtime_error("invalid reduction");
   r=id;sum++;
  }
  int prev=first.count(h.key)?first.at(h.key):-1;
  linkto.push_back(prev);first[h.key]=id;rep.push_back(p);sigs.push_back(h);level.push_back(r);
 }
 cerr<<"n "<<n<<" d "<<d<<" classes "<<rep.size()<<" symmetric_witnesses "<<sym<<endl;
 cerr<<"aut";for(auto h:orders)cerr<<" "<<h.first<<":"<<h.second;cerr<<endl;
 if(build)for(int pass=1;sum<(int)rep.size();pass++){
  int count=0;
  for(int id=0;id<(int)rep.size();id++)if(level[id]<0){
   const auto &p=rep[id];
   for(int s=2;s<=d&&level[id]<0;s++)
   for(int i=0;i<n&&level[id]<0;i++)for(int j=0;j<i;j++)
    if(wt(p[i]&~p[j])==s&&wins(p,i,j,sum+1)){
     level[id]=++sum;count++;cout<<names[id]<<" "<<i<<" "<<j<<"\n";break;
    }
  }
  cerr<<"pass "<<pass<<" added "<<count<<" unresolved "<<rep.size()-sum<<" queries "<<queries<<endl;
  if(!count)break;
 }
 cerr<<"certified "<<sum<<" queries "<<queries<<endl;
 return !rep.empty()&&sum==(int)rep.size()?0:1;
}
