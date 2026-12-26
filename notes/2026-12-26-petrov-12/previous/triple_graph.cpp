// Finite graph calculation for §7 of TripleRows.md.
#include <algorithm>
#include <cstring>
#include <functional>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
int H[12][12],cl[12],ex[12],batch[3],beginX;
long tested=0,good=0,exceptions=0;
inline bool valid(int D[][12],int upto=11){
 for(int i=0;i<=upto;i++)for(int j=i+1;j<=upto;j++)if(!D[i][j])for(int k=j+1;k<12;k++)if(!D[i][k]&&!D[j][k]){
   for(int l=0;l<12;l++)if(l!=i&&l!=j&&l!=k&&(l<=upto||k<=upto)){
      if(D[i][l]+D[j][l]+D[k][l]!=2)return false;
   }
 }
 return true;
}
void assess(){
 ++good;
 if(!valid(H))throw runtime_error("triple condition");
 for(auto& row:H){int total=0; for(int x:row)total+=x;
   if(total!=6)throw runtime_error("degree");
 }
 vector<pair<int,int>> E;
 for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)if(H[i][j])E.push_back({i,j});

 auto canMeet=[&](int x,int y){
    auto [i,j]=E[x];auto [k,l]=E[y];
    if(i==k||i==l||j==k||j==l)return true;
    int B[12][12];memcpy(B,H,sizeof B);
    --B[i][j];--B[j][i];--B[k][l];--B[l][k];
    ++B[i][k];++B[k][i];++B[j][l];++B[l][j];
    if(!valid(B))return false;
    --B[i][k];--B[k][i];--B[j][l];--B[l][j];
    ++B[i][l];++B[l][i];++B[j][k];++B[k][j];
    return valid(B);
 };
 int m=E.size();
 bool ok[36][36]{};
 for(int x=0;x<m;x++)for(int y=0;y<m;y++)ok[x][y]=canMeet(x,y);
 int foreign=0; bool badV[12]{},badE[36]{};
 for(int i=0;i<12;i++)for(int x=0;x<m;x++){
    bool yes=true;
    auto [u,v]=E[x];
    if(u==i||v==i)continue;
    for(int y=0;y<m;y++)if((E[y].first==i||E[y].second==i)&&!ok[x][y])yes=false;
    if(yes){foreign++; badV[i]=true; badE[x]=true;}
 }
 vector<int> paths;
 for(int x=0;x<m;x++)for(int i=0;i<H[E[x].first][E[x].second];i++)paths.push_back(x);
 long long left=0;
 for(int k=0;k<36;k++){
    auto [i,j]=E[paths[k]];
    if(!badV[i]&&!badV[j]&&!badE[paths[k]])left|=(1LL<<k);
 }
 vector<long long> stars;
 int nonstar=0;int witness[6]{};int slot[6]{};
 int parts[12]{};
 function<void(int,int)> step=[&](int z,int start){
    if(z==6){
       if(*max_element(parts,parts+12)<6)nonstar++;
       long long m=0;for(int p:slot)m|=1LL<<p; stars.push_back(m&left);
       return;
    }
    for(int y=start;y<int(paths.size());y++){
        int a=paths[y];bool yes=true;
        for(int j=0;j<z;j++)if(!ok[a][witness[j]]){yes=false;break;}
        if(!yes)continue;
        witness[z]=a;slot[z]=y;
        int i=E[a].first,j=E[a].second;
        parts[i]++;parts[j]++;
        step(z+1,y+1);
        parts[i]--;parts[j]--;
    }
 };
 step(0,0);
 function<bool(long long)> possible=[&](long long f){
    if(!f)return true;
    auto b=f&-f;
    for(auto m:stars)if((m&b)&&!(m&~f)&&possible(f^m))return true;
    return false;
 };
 bool covered=possible(left);
 if(foreign){
   ++exceptions;
   if(covered)throw runtime_error("unresolved case");
 }


 for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)cout<<H[i][j];
 cout<<"\n";
}
void rec(int i,int j){
 ++tested;
 if(i==11){if(valid(H))assess();return;}
 if(j==12){
    if(ex[i]||!valid(H,i))return;
    return rec(i+1,i+2);
 }
 int t=min(ex[i],ex[j]);
 if(j>i+1&&cl[j]==cl[j-1]){
   bool same=true;
   for(int z=0;z<i;z++)if(H[z][j]!=H[z][j-1]){same=false;break;}
   if(same)t=min(t,H[i][j-1]);
 }
 int avail=0;for(int z=j+1;z<12;z++)avail+=ex[z];
 for(int x=t;x>=max(0,ex[i]-avail);x--){
    H[i][j]=H[j][i]=x;
    ex[i]-=x;ex[j]-=x;
    rec(i,j+1);
    ex[i]+=x;ex[j]+=x;
 }
 H[i][j]=H[j][i]=0;
}
int main(){
 for(int a=0;a<=3;a++)for(int b=a;b<=3;b++)for(int c=b;c<=3;c++){
    int sum=a+b+c;
    if(3+2*a<sum)continue;
    batch[0]=a;batch[1]=b;batch[2]=c;
    int z=0;
    for(int x=0;x<3;x++)for(int y=0;y<=batch[x];y++)cl[z++]=x;
    beginX=z;
    for(int x=0;x<3;x++)for(int y=0;y<3-sum+2*batch[x];y++){ex[z]=4-sum+batch[x];cl[z++]=x+3;}
    memset(H,0,sizeof H);
    for(int i=0;i<beginX;i++)for(int j=i+1;j<12;j++)
       H[i][j]=H[j][i]=(j<beginX?2*(cl[i]==cl[j]):(3+cl[i]!=cl[j]));
    if(beginX==12)assess(); else rec(beginX,beginX+1);

 }
 if(good!=407||exceptions!=2)throw runtime_error("unexpected totals");
 cerr<<"PASS "<<good<<" graphs, "<<exceptions<<" excluded by partial exact cover\n";
}
