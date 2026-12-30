// C++17. Rebuild the greedy rows without an inverse table. Then cross-check.
// Each cache key (power of two, mandatory low ones) scans in numerical order.
// No legal skipped candidate can become unused later.
#include <cstdint>
#include <cassert>
#include <iostream>
#include <fstream>
#include <vector>
#include <unordered_map>
#include <array>
#include <algorithm>
using namespace std;
using U=uint64_t;
U bit(int i){assert(i>=0&&i<63);return U(1)<<i;}
int len(U x){return x?64-__builtin_clzll(x):1;}
U zeros(U x){return (bit(len(x))-1)^x;}
U spread(U x,int d){return (x<<d)|(x>>d);}
int pc(U x){return __builtin_popcountll(x);}
int main(){
 const int n=200000;
 unordered_map<U,int> used;unordered_map<U,U> nextlo;
 vector<U> a,z,f;
 for(int t=0;t<n;t++){
    U block=(t?spread(z[t-1],2):0)|(t>1?spread(z[t-2],1):0), v=0;
    if(t)for(int j=0;;j++){
      U r=bit(j),key=r|(block&(r-1));
      U& w=nextlo[key]; if(!w)w=key;
      while(w<2*r&&used.count(w))w=(w+1)|key;
      if(w<2*r){v=w;break;}
    }
    assert(!(zeros(v)&block)&&used.emplace(v,t).second);
    if(t<2000)for(U y=0;y<v;y++)assert(used.count(y)||(zeros(y)&block));
    a.push_back(v);z.push_back(zeros(v));f.push_back(~block);
 }
 cout<<"n "<<n<<" max "<<*max_element(a.begin(),a.end())<<" a596 "<<a.at(596)<<"\n";
 for(int i=0;i<32;i++)cout<<a[i]<<(i==31?'\n':' ');
 assert(a[596]==1463);
 uint64_t projections=0,transport=0,sim=0,edits=0,g2=0,nonempty=0;
 int events=0;
 for(int j=1;j<=21;j++)for(int b=0;b<=min(6,j);b++){
    int t=0,u=0;
    while(t<n&&(a[t]<bit(j)||pc((bit(j)-1)&~f[t])>b))t++;
    while(u<n&&(len(a[u])!=j+1||pc(a[u])>b+1))u++;
    assert(t==u);if(t<n){events++;assert(a[t]==bit(j)+((bit(j)-1)&~f[t]));}
 }
 for(int t=1;t<n;t++){
    for(int j=0;j<len(a[t])-1;j++){
        U w=(2*bit(j)-1)^(z[t]&(bit(j)-1));
        assert(used.at(w)<t);projections++;
    }
    if(t+2>=n)continue;
    U X=z[t],Y=z[t+1],G=f[t+1],Z=f[t+2];
    assert(!(X&~spread(X,1)&~Z));
    for(int x=0;x+2<len(a[t]);x++)if((X&bit(x))&&(X&bit(x+2))){
       U childs=spread(bit(x)|bit(x+2),1)&~spread(X,2);
       assert(!(childs&~G));assert(!(spread(childs,1)&Y));transport++;
    }
    int j=min(13,len(a[t])-2);if(j<4)continue;
    U low=bit(j)-1;
    // One change of orientation. E contains clipped and join margins.
    int cut=j/2;U P=0,E=0;
    for(int i=0;i<j;i++){
       if((i%2)==(i>=cut))P|=bit(i);
       if(i<2||i+2>=j||(i>=cut-2&&i<cut+2))E|=bit(i);
    }
    U A=X&low&~P,V=Y&P;
    if(!(A&spread(X,1))){
       assert(!(A&~Z));assert(pc(P&~Z&~E)<=2*pc(A)+2*pc(V));sim++;
       nonempty+=A!=0;
       U m=Z&P;
       if(j<=11&&len(a[t+2])>=j+2){
          for(U h=m;;h=(h-1)&m){
             U w=(2*bit(j)-1)^(A|h);assert(used.at(w)<t+2);g2++;if(!h)break;
          }
       }
    }
    // Real earlier turn for an edit from all submasks on a seven-site suffix.
    j=min(7,j);U free=f[t]&(bit(j)-1);
    U base=bit(len(a[t])-2)|(a[t]&(bit(len(a[t])-2)-1));
    for(U h=free;;h=(h-1)&free){
        U w=(base|(bit(j)-1))^h;int u=used.at(w);assert(u<t);
        assert(!(h&~spread(z[u],1)&~f[u+2]));edits++;if(!h)break;
    }
 }
 cout<<"(18) finite "<<events<<" (67) projections "<<projections<<" G parents "<<transport
 <<" piecewise (69) "<<sim<<" nonempty "<<nonempty<<" earlier words "<<g2<<" real edits "<<edits<<"\n";
 cout<<"PASS\n";
}
