#include <bits/stdc++.h>
using namespace std;
using Row=array<int,10>;
const int MX=7000;
using Mask=bitset<MX>;
Row Z[MX],a,D,picked[20];
int m,L,N,s,t;
Mask bad[MX],lim[10][8],ge[8];
long long cases=0,nodes=0;
int S[MX],K[MX];

bool ok(const Row& u,const Row&v){
 int gain=0,one=0,two=0,high=0,score=0;
 for(int j=0;j<m;j++){
   int c=u[j]+v[j]; if(c>7)return false;
   int x=c*100+D[j];
   if(x>one)two=one,one=x;else if(x>two)two=x;
   gain+=min(c,D[j]);
   if(c>0)score+=c;
 }
 
 
 if(L==9&&(one/100+two/100>=13||score-one/100<=1))return false;
 if(one/100+two/100>=13 && one%100+two%100>=10)return false;
 if(gain<t)return false;
 return true;
}

long long wits[24],cnts[24];
// The clipped residual contributions are at most b iff for some P of
// sacrificed positions with sum(D'[P])<=b, the other counts sum <= b-sum(D'[P]).
Mask atmost[1024][8];
void build(){
 for(int c=0;c<(1<<m);c++){
  for(int j=0;j<=7;j++)atmost[c][j].reset();
  for(int i=0;i<N;i++){
    int t=0;for(int u=c;u;u-=u&-u)t+=Z[i][__builtin_ctz(u)];
    for(int k=t;k<=7;k++)atmost[c][k].set(i);
  }
 }
}
inline void extend(Mask &out,const Row&r,int b){
 if(b<0)return;
 int c=0;
 for(int k=0;k<m;k++)if(r[k]>0)c|=1<<k;
 out|=atmost[c][b];
 for(int i=0;i<m;i++)if(r[i]&&r[i]<=b){
   out|=atmost[c^(1<<i)][b-r[i]];
   for(int j=0;j<i;j++)if(r[j]&&r[j]+r[i]<=b){
     out|=atmost[c^(1<<i)^(1<<j)][b-r[i]-r[j]];
     for(int k=0;k<j;k++)if(r[k]&&r[k]+r[i]+r[j]<=b)
       out|=atmost[c^(1<<i)^(1<<j)^(1<<k)][b-r[i]-r[j]-r[k]];
   }
 }
}
inline int gain(const Row&r,const Row&v){
 int a=0;
 for(int k=0;k<m;k++)a+=min(r[k],v[k]);return a;
}
inline Row lessr(const Row&r,const Row&v){
 Row a{};for(int k=0;k<m;k++)a[k]=max(0,r[k]-v[k]);return a;
}
inline int actual;
bool need(int i,int j,int depth,const Mask &allowed,Mask &todo,size_t&best){
 Row r{};
 int g=0,c1=-1,c2=-1,y1=0,y2=0;
 for(int k=0;k<m;k++){
    int y=picked[i][k]+picked[j][k];if(y>7)return true;
    if(y>y1)c2=c1,y2=y1,c1=k,y1=y;
    else if(y>y2)c2=k,y2=y;
    g+=min(y,D[k]);r[k]=max(0,D[k]-y);
 }
 if(L==9&&(y1+y2>=13||accumulate(picked[i].begin(),picked[i].end(),0)+accumulate(picked[j].begin(),picked[j].end(),0)-y1<=1))return true;
 if(g<actual)return true;
 int cnt=L-depth;
 int b1=actual+1-g,b2=actual+3-g;
 Mask candidate;
 if(y1+y2>=13&&D[c1]+D[c2]>=10){
   int h=20-y1-y2;
   for(int k=0;k<depth;k++)if(k!=i&&k!=j&&picked[k][c1]+picked[k][c2]>=h)return true;
   if(cnt)candidate|=~atmost[(1<<c1)|(1<<c2)][h-1];
 }
 if(L>=10&&g<=actual+2*(L-9)-1){
    for(int a=0;a<depth;a++)if(a!=i&&a!=j){
       int z=gain(r,picked[a]);if(z<=b1)return true;
       if(L>=11&&z<=b2){
          Row rr=lessr(r,picked[a]);
          for(int b=0;b<a;b++)if(b!=i&&b!=j&&gain(rr,picked[b])<=b2-z)return true;
          if(cnt)extend(candidate,rr,b2-z);
       }
    }
    if(cnt)extend(candidate,r,b1);
    if(cnt>=2&&L>=11&&b2>=0)extend(candidate,r,b2);
 }
 candidate&=allowed;
 auto q=candidate.count();
 if(!q)return false;
 if(q<best)best=q,todo=candidate;
 return true;
}

bool rec(int depth,Mask &mask,int){
 ++nodes;
 cnts[depth]++;
 if(depth==L){
   if(accumulate(a.begin(),a.begin()+m,0)>0)return false;Mask todo;size_t bz=0;
   for(int i=0;i<L;i++)for(int j=0;j<i;j++)if(!need(i,j,depth,mask,todo,bz))return false;
   return true;
 }

 int cnt=L-depth,rem=0;for(int j=0;j<m;j++)rem+=a[j];
 if(rem>7*cnt)return false;mask&=ge[max(0,rem-7*(cnt-1))];
 for(int j=0;j<m;j++)if(a[j]<7)mask&=lim[j][a[j]];
 if(mask.none())return false;
 Mask todo=mask&ge[(rem+cnt-1)/cnt];
 auto best=todo.count();
 for(int j=0;j<m;j++)if(a[j]>0){
    Mask z=mask & ~lim[j][(a[j]-1)/cnt];
    auto cc=z.count();
    if(cc<best)todo=z,best=cc;
 }
 if(best==0)return false;
 for(int i=depth-1;i>=0;i--)for(int j=0;j<i;j++)if(!need(i,j,depth,mask,todo,best))return false;

 for(int i=todo._Find_first();i<N;i=todo._Find_next(i)){
    const Row&u=Z[i];
    for(int j=0;j<m;j++)a[j]-=u[j];
    picked[depth]=u;
    if(!K[i]){
     K[i]=1;bad[i].reset();
     for(int k=0;k<N;k++)if(!ok(u,Z[k]))bad[i].set(k);
    }
    Mask nx=bad[i]&mask;
    if(rec(depth+1,nx,0))return true;
    mask.reset(i);
    for(int j=0;j<m;j++)a[j]+=u[j];
 }
 return false;
}
void rows(int k,int val,Row &z){
 if(k==m){if(!val){Z[N]=z;S[N]=accumulate(z.begin(),z.end(),0);N++;}return;}
 for(int j=val;j>=0;j--){z[k]=j;rows(k+1,val-j,z);}
}
void setup(){
 N=0;Row z={};
 for(int i=7;i>=0;i--)rows(0,i,z);
 assert(N<=MX);
 for(int j=0;j<8;j++)ge[j].reset();
 for(int j=0;j<m;j++){
  for(int t=0;t<=7;t++)lim[j][t].reset();

 }
 for(int i=0;i<N;i++){
  for(int j=0;j<=S[i];j++)ge[j].set(i);
  for(int j=0;j<m;j++){
    for(int t=Z[i][j];t<=7;t++)lim[j][t].set(i);

  }
 }
}
void task(){
 int e=0;
 for(int j=0;j<m;j++){a[j]=5+D[j];if(j+1<m&&D[j]==D[j+1])e|=1<<j;}
 t=s-24;actual=s-2*(L-2)-10;
 if(7*L-5*m<s||s<2*L+15||s>25+2*L-(L==9?8:L==10?5:10))return;
 if(L==11&&(s!=37||m!=8||D[m-2]<2))return;
 fill(K,K+N,0);Mask mask=ge[0];
 cases++;
 if(rec(0,mask,e))throw runtime_error("unexcluded profile");
 cout<<L<<" "<<m<<" ";for(int j=0;j<m;j++)cout<<D[j];cout<<' '<<nodes<<'\n';
}
void profiles(int k,int maxd){
 if(k==m){task();return;}
 for(int f=maxd;f>0;--f){D[k]=f;s+=f;profiles(k+1,f);s-=f;}
}
int main(){
 const int instances[][2]={{9,5},{9,6},{10,5},{10,6},{10,7},{11,8}};
 for(auto &test:instances){
  L=test[0];m=test[1];s=0;nodes=0;cases=0;
  setup();build();profiles(0,7);
  cout<<"PASS rows="<<L<<" columns="<<m<<" profiles="<<cases<<" nodes="<<nodes<<endl;
 }
}

