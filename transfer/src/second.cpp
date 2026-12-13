// Independent cross-check with nauty. Pass n d certificate as arguments.
// Build with nauty2_8_9/nauty.a.  Input: graph6, two ordered parts of size n.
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
#include "nauty.h"
using namespace std;
using U=unsigned;
constexpr int MAXSIDE=15;
using M=array<uint16_t,MAXSIDE>;
int n,d; U allmask;
int wt(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
struct Hash{
 size_t operator()(const M& a) const{
  uint64_t z=651071123;
  for(int i=0;i<n;++i)z=(z^a[i])*0x9E3779B185EBCA87ULL;
  return z;
 }
};
M read6(const string &s){
 if(s.size()!=size_t(1+((2*n)*(2*n-1)/2+5)/6)||s[0]-63!=2*n)throw runtime_error("order");
 M p{},q{};int k=0;
 for(int j=1;j<2*n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1){
  if(i>=n||j<n)throw runtime_error("not bipartite");
  p[j-n]|=1u<<i;q[i]|=1u<<(j-n);
 }
 for(int i=0;i<n;i++) if(wt(p[i])!=d||wt(q[i])!=d)throw runtime_error("degree");
 return q;
}
M canonical(const M &p, long long* aut=nullptr){
 static DEFAULTOPTIONS_GRAPH(op);
 op.defaultptn=FALSE;op.getcanon=TRUE;
 graph a[2*MAXSIDE]={},b[2*MAXSIDE]={};
 int lab[2*MAXSIDE],pt[2*MAXSIDE],orb[2*MAXSIDE];statsblk st;
 for(int i=0;i<2*n;i++){lab[i]=i;pt[i]=(i+1)%n!=0;}
 for(int j=0;j<n;j++)for(U u=p[j];u;u&=u-1){int i=lb(u);ADDONEEDGE(a,i,n+j,1);}
 densenauty(a,lab,pt,orb,&op,&st,1,2*n,b);
 if(st.errstatus)throw runtime_error("nauty");
 if(aut){ double x=st.grpsize1;for(int e=0;e<st.grpsize2;e++)x*=10; *aut=(long long)(x+0.5); }
 M c{};
 for(int j=0;j<n;j++)c[j]=uint16_t(b[n+j]>>(WORDSIZE-n));
 return c;
}
// Here the rows are masks of columns. Seek a symmetry by assigning
// one row to each column, checking all preceding symmetry equations.
int f[16];
bool complete(const M& p,int k,U used){
 if(k==n)return true;
 for(int i=0;i<n;++i)if(!(used>>i&1)){
  bool possible=true;
  for(int j=0;j<k;j++)
   if(((p[i]>>j)^(p[f[j]]>>k))&1u){possible=false;break;}
  if(possible){
   f[k]=i;
   if(complete(p,k+1,used|(1u<<i)))return true;
  }
 }
 return false;
}
unordered_map<M,int,Hash> seen;
long long bijections=0;
void proof(const M&p,int a,int b){
 vector<int> left,right;
 for(int i=0;i<n;++i){
  U x=p[i]>>a&1u,y=p[i]>>b&1u;
  if(x>y)left.push_back(i);if(x<y)right.push_back(i);
 }
 int r=left.size();if(r<2||right.size()!=left.size())throw runtime_error("invalid pair");
 U flags=(1u<<a)|(1u<<b);
 // Each candidate predecessor is checked against the already certified list.
 // Cache by the two subsets, separately for this witness.
 int known[64][64]={};
 do{
  ++bijections;
  bool found=false;
  for(int subset=1;subset<(1<<r)-1&&!found;subset++){
   U image=0;
   for(int t=0;t<r;t++)if((subset>>t)&1)image|=1u<<right[t];
   int compact=0,u=0;
   for(int j=0;j<n;j++)if(!(p[j]>>a&1u)&&(p[j]>>b&1u)){
    if(image>>j&1u)compact|=1<<u;
    ++u;
   }
   int &v=known[subset][compact];
   if(!v){
    M z=p;
    for(int t=0;t<r;t++)if((subset>>t)&1){z[left[t]]^=flags;z[right[t]]^=flags;}
    v=seen.count(canonical(z))?1:-1;
   }
   found=v==1;
  }
  if(!found)throw runtime_error("a pairing escapes");
 }while(next_permutation(right.begin(),right.end()));
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 n=stoi(argv[1]);d=stoi(argv[2]);if(n<2||n>12||d<1||d>6||2*d>n)return 3;
 nauty_check(WORDSIZE,1,2*n,NAUTYVERSIONID);
 ifstream input(argv[3]);if(!input)return 4;
 string s;int a,b,roots=0;map<long long,long long> orders;
 while(input>>s>>a>>b){
  M p=read6(s);
  long long aut=0;M key=canonical(p,&aut);orders[aut]++;
  if(a<0&&b<0){if(!complete(p,0,0))throw runtime_error("symmetry");++roots;}
  else if(a>b&&b>=0&&a<n)proof(p,a,b);
  else return 6;
  if(!seen.emplace(key,1).second)throw runtime_error("repeated");
 }
 if(!input.eof()||seen.empty())return 5;
 cout<<"n "<<n<<" d "<<d<<" classes "<<seen.size()<<" symmetric_witnesses "<<roots<<endl;
 cout<<"aut";for(auto h:orders)cout<<" "<<h.first<<":"<<h.second;cout<<endl;
 cout<<"certified "<<seen.size()<<" bijections "<<bijections<<endl;
}
