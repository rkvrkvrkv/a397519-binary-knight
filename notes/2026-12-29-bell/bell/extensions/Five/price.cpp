// Separate exact checker for the universal inequalities in the auxiliary-row boxes.
// g++ -O3 -std=c++17 price.cpp -o price
// The Python stage restricts all coefficients and dimensions before encoding.
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
#include <stdexcept>
#include <cstdint>
using namespace std;
using Long=__int128_t;
using i64=int64_t;
using V=array<i64,5>;
constexpr i64 W=i64(1)<<22, H=i64(1)<<15, B=i64(1)<<44;
void need(bool x){ if(!x) throw runtime_error("invalid input or inequality"); }
i64 readi(i64 lo=0,i64 hi=B){
    i64 n=0; need(bool(cin>>n)); need(n>=lo && n<=hi); return n;
}
struct Rule{ int X,Y; i64 mass; };
struct Plane{ int X,Y; Long a,b,c,d; };
vector<Rule> rules;
int bins;
i64 sum(const V& point,int mask){
    i64 result=0;
    for(int i=0;i<5;i++) if(mask>>i&1) result+=point[i];
    return result;
}
pair<Long,Long> bound(i64 x1,i64 x2,i64 y1,i64 y2,Long mass){
    if(x2<=0 || y2<=0) return {0,0};
    i64 x=x1+x2>0?x1+x2:x2;
    i64 y=y1+y2>0?y1+y2:y2;
    i64 r=(2*H*x+x+y)/(2*(x+y));
    need(0<=r && r<=H);
    return {mass*4*(H-r)*(H-r),mass*4*r*r};
}
// Largest products at most 5*2^22 * 2^32 * 2^44 per term, at most
// 256 distinct terms, hence every intermediate fits in signed 128 bits.
void tile(V low,V high,Long limit){
    ++bins;
    need(bins<=2000000);
    vector<Plane> planes;
    Long crude=0;
    for(auto rule:rules){
        i64 xl=sum(low,rule.X),xh=sum(high,rule.X);
        i64 yl=-sum(high,rule.Y),yh=-sum(low,rule.Y);
        auto [a,b]=bound(xl,xh,yl,yh,rule.mass);
        auto [c,d]=bound(-xh,-xl,-yh,-yl,rule.mass);
        if(a||b||c||d){
            planes.push_back({rule.X,rule.Y,a,b,c,d});
            crude+=max(Long(0),max(a*xh+b*yh,-c*xl-d*yl));
        }
    }
    if(crude<=limit) return;
    int mask=0,best=0;
    for(int i=4;i>=0;i--){
        if(low[i]<high[i])mask|=1<<i;
        if(high[i]-low[i]>high[best]-low[best])best=i;
    }
    V p{};
    for(int k=mask;;k=(k-1)&mask){
        for(int i=0;i<5;i++) p[i]=(k>>i&1)?high[i]:low[i];
        Long v=0;
        for(auto plane:planes){
            auto [X,Y,a,b,c,d]=plane;
            i64 x=sum(p,X),y=-sum(p,Y);
            v+=max(Long(0),max(a*x+b*y,-c*x-d*y));
        }
        if(v>limit){
            need(high[best]-low[best]>=2);
            i64 mid=low[best]+(high[best]-low[best])/2;
            V left=high,right=low;
            left[best]=right[best]=mid;
            tile(low,left,limit);tile(right,high,limit);
            return;
        }
        if(k==0) return;
    }
}
int main(){
    size_t count=readi(1,10000000), total=0;
    for(size_t id=1;id<=count;id++){
        need(readi(1,count)==(i64)id);
        int mode=readi(0,2);
        Long a=readi(), b=readi(), c=readi();
        Long price[5][5]={};
        if(mode==2)for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)
            price[i][j]=price[j][i]=readi();
        int q=readi(1,256);
        rules.clear();
        for(int z=0;z<q;z++){
            int x=0,y=0;
            for(int j=0;j<5;j++){
                int s=readi(-1,1);
                if(s==1)x|=1<<j;
                if(s==-1)y|=1<<j;
            }
            need(x!=0);
            rules.push_back({x,y,readi(1,B)});
        }
        bins=0;
        for(int J=1;J<32;J++){
            int n=__builtin_popcount((unsigned)J);
            if(n<3)continue;
            bool tied=n==3 && mode==2;
            for(int center=0;center<5;center++){
                if(tied ? !(J>>center&1) : center>0)continue;
                Long cost=a+b*n+c*(n-(J&1));
                if(tied)for(int k=0;k<5;k++)if(J>>k&1)cost+=price[center][k];
                Long limit=cost*W*H*H;
                if(n==3 && mode==1)limit=limit*8/7;
                // Normalize one coordinate at the NEGATIVE end.
                for(int fixed=0;fixed<5;fixed++)if(J>>fixed&1){
                    int freebits=J^(1<<fixed);
                    for(int pos=freebits;;pos=(pos-1)&freebits){
                        V lo{},hi{};
                        for(int j=0;j<5;j++)if(J>>j&1){
                            i64 r=tied && j!=center ? 3*W/4:W;
                            if(fixed==j) lo[j]=hi[j]=-r;
                            else if(pos>>j&1)hi[j]=r;
                            else lo[j]=-r;
                        }
                        tile(lo,hi,limit);
                        if(!pos)break;
                    }
                }
            }
        }
        total+=bins;
    }
    cin>>ws;need(cin.eof());
    cout<<"Certified "<<count<<" distinct box tests on "<<total<<" subboxes."<<endl;
}

