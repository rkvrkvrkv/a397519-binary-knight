#include <bits/stdc++.h>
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
bool symm(const M& p){M c{},col{};
 for(int i=0;i<n;++i)for(U x=p[i];x;x&=x-1)col[lb(x)]|=1u<<i;
 uint64_t row[MAX]={},cost[MAX]={};
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  uint64_t a=1ULL<<(5*wt(p[i]&p[j])),b=1ULL<<(5*wt(col[i]&col[j]));
  row[i]+=a;row[j]+=a;cost[i]+=b;cost[j]+=b;
 }
 for(int i=0;i<n;++i){
  for(int j=0;j<n;++j)if(row[i]==cost[j])c[i]|=1u<<j;
  if(!c[i])return false;
 }
 return symmetric(p,full,c);}
struct H{size_t operator()(const M&x)const{uint64_t z=77;for(int a=0;a<n;a++)z=(z^x[a])*0x9E3779B185EBCA87ULL;return z;}};
unordered_map<M,int,H> memo;
M R;long long calls;vector<pair<M,U>> proof;
bool forceWin(M S,int depth);
bool pairBad(const M&S,U flag,U x,U y,vector<U> &edges,int depth){
 if(!y)return true;
 U b=y&-y;
 for(U t=x;t;t&=t-1){
  U f=t&-t;
  bool allowed=true;
  for(U subset:edges){
   
   if(wt(y)==1)break; // last operation is redundant by column interchange
   M T=S;U bits=subset|f|b;
   for(U q=bits;q;q&=q-1)T[lb(q)]^=flag;
   if(forceWin(T,depth-1)){allowed=false;break;}
  }
  if(!allowed)continue;
  int m=edges.size();
  for(int l=0;l<m;l++)edges.push_back(edges[l]|f|b);
  if(pairBad(S,flag,x^f,y^b,edges,depth))return true;
  edges.resize(m);
 }
 return false;
}
bool forceWin(M S,int depth){
 sort(S.begin(),S.begin()+n,greater<U>());
 auto it=memo.find(S);
 if(it!=memo.end()){
  if(it->second==100)return true;
  if(it->second>=depth)return false;
 }
 else if(S!=R){
  if(improves(R,S,n)||symm(S)){if(memo.size()<1500000)memo[S]=100;return true;}
 }
 if(depth||memo.size()<1500000)memo[S]=depth;
 if(!depth)return false;
 calls++;
 U cols[30]={};for(int a=0;a<n;a++)for(U u=S[a];u;u&=u-1)cols[lb(u)]|=1u<<a;
 for(int k=2;k<=d;k++)
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  U x=cols[i]&~cols[j],y=cols[j]&~cols[i];
  if(wt(x)!=k)continue;
  vector<U> edges{0};
  if(!pairBad(S,(1u<<i)|(1u<<j),x,y,edges,depth)){
   memo[S]=100;proof.push_back({S,(1u<<i)|(1u<<j)});return true;
  }
 }
 return false;
}

int main(int argc,char** argv){
 if(argc!=4)return 1;
 n=atoi(argv[1]);d=atoi(argv[2]);full=(1u<<n)-1;
 if(n<3||n>15||d!=3)return 1;
 int depth=atoi(argv[3]),num=0;
 while(cin>>R[0]){
  for(int i=1;i<n;i++)if(!(cin>>R[i]))return 1;
  memo.clear();calls=0;proof.clear();
  bool good=forceWin(R,depth);
  if(!good){for(int i=0;i<n;i++)cerr<<R[i]<<" ";cerr<<endl;bad++;}
  else {
    sym++;cout<<proof.size();for(int i=0;i<n;i++)cout<<" "<<R[i];cout<<"\n";
    for(auto &e:proof){
      cout<<e.second;
      for(int i=0;i<n;i++)cout<<" "<<e.first[i];
      cout<<"\n";
    }
    cout.flush();
  }
 }
 cerr<<"# "<<n<<" "<<d<<" sym "<<sym<<" bad "<<bad<<"\n";
}
