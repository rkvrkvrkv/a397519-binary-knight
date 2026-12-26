// Independent orientation check for eight outside vertices.
// The actual call is: orient6 4 33221100
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int N=8;
using Chart=array<int,N>;
Chart degree_,left_;
int h[N][N]{};
vector<Chart> allowed,options;
long long total=0,bad=0;

// Try all ways of counting copies of edge ij directed from its
// first endpoint. A solution consumes the chart b exactly.
bool feasible(Chart& b,int i,int j){
    if(i==N-1)return b[i]==0;
    if(j==N)return b[i]==0 && feasible(b,i+1,i+2);
    int t=h[i][j];
    if(!t)return feasible(b,i,j+1);
    int lo=max(0,t-b[j]),hi=min(t,b[i]);
    for(int x=hi;x>=lo;x--){
        b[i]-=x;b[j]-=t-x;
        if(feasible(b,i,j+1))return true;
        b[i]+=x;b[j]+=t-x;
    }
    return false;
}
void triangle(int i,int j){
    if(i==N-1){
        if(left_[i])return;
        ++total;
        for(auto b:options)if(feasible(b,0,1))return;
        ++bad;
        for(int r=0;r<N;r++)for(int s=r+1;s<N;s++)cout<<h[r][s];
        cout<<"\n";
        return;
    }
    if(j==N){
        if(!left_[i])triangle(i+1,i+2);
        return;
    }
    // If consecutive future vertices have equal degrees and identical
    // columns up to row i, they may be exchanged before filling row i.
    int high=min(left_[i],left_[j]);
    if(j>i+1 && degree_[j]==degree_[j-1]){
        bool same=true;
        for(int z=0;z<i;z++)if(h[z][j]!=h[z][j-1])same=false;
        if(same)high=min(high,h[i][j-1]);
    }
    int avail=accumulate(left_.begin()+j+1,left_.end(),0);
    for(int t=high;t>=0 && left_[i]-t<=avail;t--){
        h[i][j]=t;
        left_[i]-=t;left_[j]-=t;
        triangle(i,j+1);
        left_[i]+=t;left_[j]+=t;
        h[i][j]=0;
    }
}
void degrees(int i,int need,int cap){
    if(i==N){
        if(need)return;
        options.clear();
        for(auto b:allowed){
            bool ok=true;
            for(int j=0;j<N;j++)if(b[j]>degree_[j])ok=false;
            if(ok)options.push_back(b);
        }
        triangle(0,1);
        return;
    }
    for(int t=min(need,cap);t>=0&&t*(N-i)>=need;--t){
        left_[i]=degree_[i]=t;
        degrees(i+1,need-t,t);
    }
}
int main(int argc,char** argv){
    if(argc!=3||string(argv[1])!="4"||string(argv[2])!="33221100"){
        cerr<<"Usage: orient6 4 33221100\n";
        return 2;
    }
    Chart b{};
    for(int i=0;i<N;i++)b[i]=argv[2][i]-'0';
    int sum=accumulate(b.begin(),b.end(),0);
    do{allowed.push_back(b);}while(prev_permutation(b.begin(),b.end()));
    degrees(0,2*sum,4);
    cout<<"graphs="<<total<<" bad="<<bad<<"\n";
    return bad!=0||total!=36101;
}
