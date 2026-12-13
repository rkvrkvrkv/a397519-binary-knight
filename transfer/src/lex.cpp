// Exact extremal-prefix and local-strategy verifier for d=3.
// No graph library or external enumerator. Rows stored with first bit highest.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using U=unsigned;
constexpr int MAX=16;
using M=array<U,MAX>;
U full;int n,d;long long ac[MAX],lx[MAX],ok[MAX],sym=0,bad=0;
int wt(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
U bit(int j){return 1u<<(n-1-j);}
struct Parts{U a[MAX];int r;};
// Given an ordered display A and test array B, is there a permutation of the
// rows and columns of B giving a lexicographic improvement over A?
bool better(const M&A,const M&B,int row,U remain,const Parts &g){
 if(!remain)return false;
 for(U t=remain;t;t&=t-1){
  int i=lb(t); U u=B[i];bool skip=false;
  for(int j=0;j<i;j++)if((remain>>j&1)&&B[j]==u){skip=true;break;}
  if(skip)continue;
  U v=0; Parts h;h.r=0;
  for(int j=0;j<g.r;j++){
   U r=g.a[j],a=r&u;int w=wt(a),b=wt(r);
   v=(v<<b)|(((1u<<w)-1)<<(b-w));
   if(a)h.a[h.r++]=a;
   if(a!=r)h.a[h.r++]=r^a;
  }
  if(v>A[row])return true;
  if(v==A[row]&&better(A,B,row+1,remain^(1u<<i),h))return true;
 }
 return false;
}
bool improves(const M&A,const M&B,int k){
 Parts g;g.a[0]=full;g.r=1;return better(A,B,0,(1u<<k)-1,g);
}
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
  if(ok&&symmetric(p,others,next))return true;
 }
 return false;
}
bool symm(const M& p){M c;c.fill(full);return symmetric(p,full,c);}
// Every second-column-only row in a prefix must have an earlier
// partner exclusive to the first column. Try *all* such injections.
// A single improving subexchange rules out a proposed injection.
bool pairing(const M &R,int k,U flag,U x,U y,vector<U> &edges){
 if(!y)return true;
 U b=y&-y;
 for(U t=x&(b-1);t;t&=t-1){
  U f=t&-t;
  bool allowed=true;
  for(U subset:edges){
   M T=R;U bits=subset|f|b;
   for(U q=bits;q;q&=q-1)T[lb(q)]^=flag;
   if(improves(R,T,k)||(k==n&&symm(T))){allowed=false;break;}
  }
  if(!allowed)continue;
  int m=edges.size();
  for(int l=0;l<m;l++)edges.push_back(edges[l]|f|b);
  if(pairing(R,k,flag,x^f,y^b,edges))return true;
  edges.resize(m);
 }
 return false;
}
bool possible(const M &R,int k){
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  U x=0,y=0;
  for(int a=0;a<k;a++){
   U v=R[a];
   if(v&bit(i)){if(!(v&bit(j)))x|=1u<<a;}
   else if(v&bit(j))y|=1u<<a;
  }
  if(!y||wt(x)<2)continue;
  vector<U> edges{0};
  if(!pairing(R,k,bit(i)|bit(j),x,y,edges))return false;
 }
 return true;
}
M R{}; int h[MAX]={};set<M> needProof;
void rec(int k);
// Column sums now equal h. Within an equal-height run the next
// row has a prefix of ones and a suffix of zeros.
void add(int k,int j,int need,U val){
 if(j==n){
  if(need|| (k&&val>R[k-1]))return;
  R[k]=val;ac[k]++;
  if(improves(R,R,k+1))return;
  lx[k]++;
  if(k+1==n&&symm(R)){sym++;return;}
  if(!possible(R,k+1))return;
  ok[k]++;
  if(k+1==n){
   bad++;needProof.insert(R);return;
  }
  for(int i=0;i<n;i++)h[i]+=!!(val&bit(i));
  rec(k+1);
  for(int i=0;i<n;i++)h[i]-=!!(val&bit(i));
  return;
 }
 if(k&&val>R[k-1])return;
 int e=j+1;while(e<n&&h[e]==h[j])e++;
 int start=max(max(0,need-(n-e)),d-h[j]==n-k?e-j:0);
 int end=min(need,h[j]==d?0:e-j);
 for(int z=end;z>=start;z--)add(k,e,need-z,val|(((1u<<z)-1)<<(n-j-z)));
}
void rec(int k){add(k,0,d,0);}
M readRows(istream& f){
 M p{};int a[MAX]={};
 for(int i=0;i<n;i++){
  if(!(f>>p[i])||p[i]>full||wt(p[i])!=3)throw runtime_error("invalid row");
  for(int j=0;j<n;j++)a[j]+=(p[i]>>j)&1;
 }
 for(int j=0;j<n;j++)if(a[j]!=3)throw runtime_error("invalid column");
 return p;
}
// Here column flags are ordinary integer bit masks. The targets in the
// proof are sorted by rows. Success only depends on row/column equivalence.
bool check(const M& target,const M& S,U flags,const set<M>& prior){
 if(flags>full||wt(flags)!=2)return false;
 U first=flags&-flags,second=flags^first;
 vector<int> left,right;
 for(int i=0;i<n;i++){
  if((S[i]&flags)==first)left.push_back(i);
  if((S[i]&flags)==second)right.push_back(i);
 }
 int m=left.size();if(m<2||m>3||right.size()!=left.size())return false;
 do{
  bool won=false;
  for(int subset=1;subset<(1<<m)-1&&!won;subset++){
   M T=S;
   for(int a=0;a<m;a++)if((subset>>a)&1){
    T[left[a]]^=flags;T[right[a]]^=flags;
   }
   sort(T.begin(),T.begin()+n,greater<U>());
   won=prior.count(T)||improves(target,T,n)||symm(T);
  }
  if(!won)return false;
 }while(next_permutation(right.begin(),right.end()));
 return true;
}
int main(int argc,char** argv){
 if(argc!=3)return 1;
 n=atoi(argv[1]);if(n<6||n>15)return 2;
 d=3;full=(1u<<n)-1;
 rec(0);
 cout<<"n "<<n<<" d "<<d<<" final prefixes "<<ac[n-1]
     <<" lex "<<lx[n-1]<<" symmetric "<<sym<<" residual "<<needProof.size()<<endl;
 if((long long)needProof.size()!=bad)return 3;
 ifstream f(argv[2]);if(!f)return 4;
 int cnt=0,steps=0,t;
 while(f>>t){
  if(t<=0)throw runtime_error("empty strategy");
  M target=readRows(f);
  if(!needProof.erase(target))throw runtime_error("duplicate or unknown root");
  set<M> prior;
  for(int i=0;i<t;i++){
   U flags;if(!(f>>flags))throw runtime_error("flags");
   M S=readRows(f);
   if(!check(target,S,flags,prior))throw runtime_error("unjustified move");
   prior.insert(S);++steps;
  }
  if(!prior.count(target))throw runtime_error("target not reached");
  ++cnt;
 }
 cout<<"roots "<<cnt<<" verified moves "<<steps<<" uncovered "<<needProof.size()<<endl;
 return (!f.eof()||!needProof.empty())?5:0;
}
