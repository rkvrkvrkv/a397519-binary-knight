#include <bits/stdc++.h>
using namespace std;
using Row=array<int,10>;
const int MX=7000;
using Mask=bitset<MX>;
Row Z[MX],a,D,picked[20];
int m,L,N,s,t;
Mask lim[10][8],ge[8];
long long cases=0,nodes=0;
int S[MX],K[MX];


int rank0,delta1;
long long cnts[20];
Mask atmost[256][8],fullmask;

int Q[MX][256],Q0[256];
int pickedid[20];
void build(){
 for(int c=0;c<(1<<m);c++){
  for(int j=0;j<=7;j++)atmost[c][j].reset();
  for(int i=0;i<N;i++){
    int t=0;for(int u=c;u;u-=u&-u)t+=Z[i][__builtin_ctz(u)];
    for(int k=t;k<=7;k++)atmost[c][k].set(i);
    Q[i][c]=t;
  }
 }
}
int thin[256],how;

bool rec(int depth,Mask &mask,int){
 ++nodes;
 cnts[depth]++;
 int cnt=L-depth,rem=0;for(int j=0;j<m;j++)rem+=a[j];
 if(rem>7*cnt)return false;
 Mask todo;
 size_t best=100000;
 if(cnt){
  mask&=ge[max(0,rem-7*(cnt-1))];
  for(int j=0;j<m;j++)if(a[j]<7)mask&=lim[j][a[j]];
  if(mask.none())return false;
  todo=mask&ge[(rem+cnt-1)/cnt];
  best=todo.count();
  for(int j=0;j<m;j++)if(a[j]>0){
    Mask z=mask & ~lim[j][(a[j]-1)/cnt];
    auto cc=z.count();
    if(cc<best)todo=z,best=cc;
  }
  if(best==0)return false;
 }else mask.reset();
 int high[256],low[256],active[256],ac=0;
 for(int u=0;u<how;u++){
    int c=thin[u],p=Q0[c],b=7*cnt;
    for(int i=0;i<depth;i++)p-=max(0,2-Q[pickedid[i]][c]);
    if(p<=0&&c!=(1<<m)-1)return false;
    for(int w=c;w;w&=w-1)b-=a[__builtin_ctz(w)];
    int z=p-2*(b/7)-max(0,b%7-5);
    z=max(z,(c==(1<<m)-1?0:1));
    if(z>4)continue;
    high[c]=p;low[c]=z;
    active[ac++]=c;
 }
 for(int di=0;di<=1;di++)for(int i=depth-1;i>=0;i--)for(int j=di?i-1:i;j>=0;j--){
   if(!di&&j<i)break;
   bool any=false;Mask opts;
   if(di){
     int x=0,x2=0,c1=-1,c2=-1,S=0;
     for(int c=0;c<m;c++){
       int w=picked[i][c]+picked[j][c];S+=w;
       if(w>x)x2=x,c2=c1,x=w,c1=c;
       else if(w>x2)x2=w,c2=c;
     }
     if(x>7)continue;
     if(L<10){
       if(x+x2>=13||S-x<=1)continue;
     }else if(x+x2>=13&&D[c1]+D[c2]>=10){
       for(int l=0;l<depth;l++)if(l!=i&&l!=j&&picked[l][c1]+picked[l][c2]+x+x2>=20)any=true;
       if(any)continue;
       if(cnt)opts|=~atmost[(1<<c1)|(1<<c2)][19-x-x2];
     }
   }
   for(int v=0;v<ac;v++){
     int c=active[v],need=(di?4:delta1)-max(0,Q[pickedid[i]][c]-2);
     if(di)need-=max(0,Q[pickedid[j]][c]-2);
     if(need<low[c])continue;
     if(high[c]<=need){any=true;break;}
     if(cnt){
       int b=7*cnt;
       for(int w=c;w;w&=w-1)b-=a[__builtin_ctz(w)];
       if((high[c]-need)*6>b)opts|=atmost[c][0];else opts|=atmost[c][1];
     }
   }
   if(any)continue;
   opts&=mask;
   size_t nb=opts.count();if(!nb)return false;
   if(nb<best)best=nb,todo=opts;
 }
 if(!cnt)return true;
 for(int i=todo._Find_first();i<N;i=todo._Find_next(i)){
    const Row&u=Z[i];
    for(int j=0;j<m;j++)a[j]-=u[j];
    picked[depth]=u;pickedid[depth]=i;
    Mask nx=mask;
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
 rank0=25+2*L-s;
 if(rank0<11||rank0>12||5*m+s>7*L)return;
 delta1=14-rank0;
 how=0;
 for(int c=0;c<(1<<m);c++){
  int v=s,b=7*L;
  for(int x=c;x;x&=x-1)v-=D[__builtin_ctz(x)],b-=a[__builtin_ctz(x)];
  Q0[c]=v;
  if(v-2*(b/7)-max(0,b%7-5)<=4)thin[how++]=c;
 }
 Mask mask=ge[3];
 for(int u=0;u<how;u++){
   int c=thin[u];if(Q0[c]<=2&&Q0[c]>0)mask&=~atmost[c][2-Q0[c]];
 }
 cases++;
 if(rec(0,mask,e))throw runtime_error("unexcluded profile");
 cout<<L<<" "<<m<<" ";for(int j=0;j<m;j++)cout<<D[j];cout<<' '<<nodes<<'\n';
}
void profiles(int k,int maxd){
 if(k==m){task();return;}
 for(int f=maxd;f>0;--f){D[k]=f;s+=f;profiles(k+1,f);s-=f;}
}
int main(){
 const int instances[][2]={{8,5},{9,5},{9,6},{10,5},{10,6},{10,7}};
 for(auto &test:instances){
  L=test[0];m=test[1];s=0;nodes=0;cases=0;
  setup();build();profiles(0,7);
  cout<<"PASS rows="<<L<<" columns="<<m<<" profiles="<<cases<<" nodes="<<nodes<<endl;
 }
}

