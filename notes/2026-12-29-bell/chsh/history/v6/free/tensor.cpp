#include <iostream>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <cstdlib>
using namespace std;
constexpr int N=6561;
using ll=int64_t;
using Arr=array<ll,N>;
constexpr int powers[8]={1,3,9,27,81,243,729,2187};
static Arr stack[170];
ll count_boxes=0,small=0,closed=0;
int depth=0;
constexpr ll up2(ll s){return s>0?(s+1)/2:s/2;}
constexpr ll up4(ll s){return s>0?(s+3)/4:s/4;}
bool solve(Arr& p,int step,unsigned signs){
    ++count_boxes; depth=max(depth,step);
    if(step==2 && signs==0){++small;return true;}
    if(*max_element(p.begin(),p.end())<0){++closed;return true;}
    if(step>=150){cerr<<"limit at "<<step<<endl;return false;}
    int idx=step%8;
    int h=powers[idx];Arr& high=stack[step+1];
    for(int base=0;base<N;base+=3*h){
      for(int j=base;j<base+h;++j){
        ll a=p[j],b=p[j+h],c=p[j+2*h];
        high[j]=p[j+2*h]=up4(a+2*b+c);
        high[j+h]=up2(b+c); high[j+2*h]=c;
        p[j+h]=up2(a+b);
      }}
    return solve(p,step+1,signs*2)&&solve(high,step+1,signs*2+1);
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    ifstream f(argv[1]);
    for(auto& x:stack[0]) if(!(f>>x)||x<=-(1LL<<58)||x>=(1LL<<58))return 2;
    bool ok=solve(stack[0],0,0);
    cout<<(ok?"PASS":"FAIL")<<" boxes "<<count_boxes<<" depth "<<depth<<" small "<<small<<" negative "<<closed<<endl;
    return ok?0:1;
}
