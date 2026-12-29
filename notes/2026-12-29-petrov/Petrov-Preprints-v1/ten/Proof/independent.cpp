#include <cassert>
#include <algorithm>
#include <numeric>
#include <array>
#include <vector>
#include <iostream>
using namespace std;
using Row=array<int,3>;using Mat=array<Row,7>;
int k,d,p,T,q,g;Mat M;
int center[3];
vector<int> X;
long long tested,valid;
int L[7];

bool covers(int s,int t,int l){return (t-s+T)%T<l;}
// cap[S][j] counts slots of letter j whose active rows lie entirely in S.
void inspect(vector<int> X){
 sort(X.begin(),X.end());tested++;
 int cap[128][3]={},inside[7][3]={};

 for(int t=0;t<T;t++){
  int z=0;for(int i=0;i<7;i++)if(covers(X[i],t,d))z|=1<<i;
  for(int j=0;j<3;j++)if(covers(center[j],t,p))cap[z][j]++;
 }
 for(int i=0;i<7;i++)for(int s=0;s<128;s++)if(s>>i&1)
  for(int j=0;j<3;j++)cap[s][j]+=cap[s^(1<<i)][j];
 for(int i=0;i<7;i++)for(int j=0;j<3;j++)inside[i][j]=p-cap[127^(1<<i)][j];
 auto search=[&](auto&self,int i,int U)->void{
  if(i==7){
   int demand[128][3]={};
   for(int a=0;a<7;a++)for(int j=0;j<3;j++)demand[1<<L[a]][j]=M[a][j];
   for(int s=1;s<127;s++){
    int l=s&-s;for(int j=0;j<3;j++){
     if(s>l)demand[s][j]=demand[l][j]+demand[s-l][j];
     if(demand[s][j]<cap[s][j])return;
    }
   }
   valid++;cout<<T;for(int u:L)cout<<' '<<X[u]; for(int u:center)cout<<' '<<u;cout<<'\n';
   return;
  }
  for(int r=i>0&&M[i]==M[i-1]?L[i-1]+1:0;r<7;r++)if(!(U>>r&1)){
   bool ok=true;
   for(int j=0;j<3;j++)if(inside[r][j]<M[i][j])ok=false;
   for(int a=0;a<i;a++)for(int j=0;j<3;j++)if(M[a][j]+M[i][j]>p-cap[127^(1<<L[a])^(1<<r)][j])ok=false;
   if(ok){L[i]=r;self(self,i+1,U|(1<<r));}
  }
 };
 search(search,0,0);
}
void enumX(int rem,int lo){
 if(rem==0){inspect(X);return;}
 for(int t=lo;t<g;t++){
  for(int y=t;y<T;y+=g)X.push_back(y);
  enumX(rem-1,t);X.resize(X.size()-q);
 }
}
void solve(){
 g=gcd(T,d);q=T/g;tested=valid=0;
 vector<int>bias(T),neg(g);
 for(int b=0;b<(T==p?1:T);b++)for(int c=0;c<(T==p?1:T);c++){
  center[1]=b;center[2]=c;
  fill(bias.begin(),bias.end(),0);
  for(int i:center){bias[i]++;bias[(i+p)%T]--;}
  int cnt=0;bool ok=true;
  for(int i=0;i<g&&ok;i++){
   int s=0,minv=0,sum=0;
   for(int t=i,j=0;j<q;j++,t=(t+d)%T){
    s+=bias[t];minv=min(minv,s);sum+=s;bias[t]=s;
   }
   cnt+=sum-q*minv;if(s||cnt>7)ok=false;neg[i]=minv;
  }
  if(!ok||(7-cnt)%q)continue;
  X.clear();for(int i=0;i<T;i++)for(int j=neg[i%g];j<bias[i];j++)X.push_back(i);
  enumX((7-cnt)/q,0);
 }
 if(valid)cerr<<"T="<<T<<" count "<<tested<<" hall "<<valid<<endl;
}

int main(){
 k=11;d=33;p=77;
 M={Row{33,0,0},Row{33,0,0},Row{7,5,21},Row{1,32,0},Row{1,32,0},Row{1,4,28},Row{1,4,28}};
 long long all=0;
 for(T=p;T<=7*d;T++){
  solve();
  // At T=77 all letters are active everywhere. Each row configuration
  // is a translate of {0,11,...,66}. The word check fixes one translate.
  if(T==p && tested!=11)return 2;
  long long normalized=(T==p ? 1 : tested);
  cout<<T<<" "<<normalized<<" "<<tested<<" "<<valid<<"\n";
  all+=normalized;
  if(valid){cerr<<"Surviving Hall assignment at "<<T<<endl;return 1;}
 }
 cout<<"PASS: 155 palette lengths, "<<all<<" normalized arrangements, zero survivors."<<endl;
}
