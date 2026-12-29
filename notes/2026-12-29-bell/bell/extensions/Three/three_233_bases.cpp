// Independent (2,3,3) check by interpolation at six input profiles.
// c++ -std=c++17 -O3 three_233_bases.cpp -o three_233_bases
// No weight search, vertex symmetries, determinant bounds or modular ranks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

constexpr int n=18, N=1<<n, all=N-1;
using R=std::array<int,6>;
using Basis=std::array<R,6>;
using Cut=std::pair<int,int>;
int bits[N], idx[N]; bool spanning[N];
R points[n];
std::set<Cut> cuts;

int det(const Basis &B,int mask,int col) {
    if (!mask) return 1;
    int sign=1,r=0;
    for (int i=0;i<6;++i) if ((mask>>i)&1) {
        if (B[i][col]) r+=sign*B[i][col]*det(B,mask^(1<<i),col+1);
        sign=-sign;
    }
    return r;
}

void visit_basis(int mask) {
    Basis B; int m=0;
    for (int k=0;k<n;++k) if ((mask>>k)&1) B[m++]=points[k];
    if (!det(B,63,0)) return;
    spanning[mask]=true;
    // We need only the signs of the interpolants. The values at all
    // points are the six specified values times these coefficients,
    // with an overall factor det(B). Both orientations occur.
    R expansion[n];
    for (int t=0;t<n;++t) for (int k=0;k<6;++k) {
        Basis T=B; T[k]=points[t];
        expansion[t][k]=det(T,63,0);
    }
    // A vertex of the normalized system satisfies six independent
    // affine constraints with values in {-1,0,1}.
    for (int code=0;code<729;++code) {
        R a; int r=code;
        for(int i=0;i<6;++i){ a[i]=r%3-1; r/=3; }
        int lo=0, hi=0, X=0, Y=0, Z=0;
        for (int i=0;i<n;++i) {
            int v=0;
            for (int j=0;j<6;++j) v+=a[j]*expansion[i][j];
            if (v>0) hi|=1<<i;
            else if (v<0) lo|=1<<i;
            else {
                X|=1<<(i/9); Y|=1<<((i/3)%3); Z|=1<<(i%3);
            }
        }
        if (bits[lo]>11||bits[hi]>11||X==3||Y==7||Z==7) continue;
        cuts.emplace(lo,hi);
    }
}

int main() {
    for (int i=0;i<n;++i) {
        int x=i/9,y=(i/3)%3,z=i%3;
        points[i]={x,z==0,y==0,z==1,y==1,1};
    }
    for (int a=1;a<N;++a) bits[a]=1+bits[a&(a-1)];
    for (int i=0;i<n;++i) idx[1<<i]=i;
    int vertices=0,bases=0;
    for (int a=1;a<N;++a) {
        if (bits[a]==6) {visit_basis(a);bases+=spanning[a];}
        else if (7<=bits[a]&&bits[a]<=15) {
            for(int t=a;t;t&=t-1) if (spanning[a^(t&-t)]) {
                spanning[a]=true;
                ++vertices;
                break;
            }
        }
    }
    std::cout<<"bases "<<bases<<"\nspanning masks "<<vertices
             <<"\nordered comparisons "<<cuts.size()<<std::endl;
    // Directly index all comparisons applicable to every mask. For an
    // oriented support A and lower/upper parts L,H we must have A avoid H
    // and B consist of A minus L together with a subset of H.
    std::vector<Cut> C(cuts.begin(),cuts.end());
    std::vector<std::vector<int>> index(N),graph(N);
    for (int k=0;k<int(C.size());++k) {
        auto [l,h]=C[k];
        int u=all^h;
        for (int a=u;a;a=(a-1)&u)
            if (bits[a]>=7&&spanning[a]&&bits[a&~l]+bits[h]>=7)
                index[a].push_back(k);
    }
    // Reverse the numeric ordering of masks within each size class.
    // Use large sizes first to reduce the search tree.
    auto before=[](int a,int b){
        return bits[a]>bits[b] || (bits[a]==bits[b] && a>b);
    };
    std::vector<int> seen(N);
    std::uint64_t edges=0,triples=0;
    for (int a=1;a<N;++a) {
        for(int k:index[a]) {
            auto [l,h]=C[k]; int r=a&~l;
            for(int t=h;t;t=(t-1)&h){
                int b=t|r;
                if (seen[b]!=a&&bits[b]>=7&&spanning[b]&&before(a,b)){
                    seen[b]=a; graph[a].push_back(b);
                }
            }
        }
        edges+=graph[a].size();
    }
    std::cout<<"compatible pairs "<<edges<<std::endl;
    std::vector<int> lookup(N);
    std::vector<char> mark(N);
    for (int a=1;a<N;++a) {
        for(int b:graph[a]) lookup[b]=a;
        for(int b:graph[a]) {
            std::vector<int> common;
            for(int c:graph[b]) if(lookup[c]==a)
                common.push_back(c);
            triples+=common.size();
            if (common.size()<2) continue;
            for(int c:common) mark[c]=true;
            for(int c:common) for(int d:graph[c]) if(mark[d]){
                std::cout<<"quadruple "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";
                return 1;
            }
            for(int c:common) mark[c]=false;
        }
    }
    std::cout<<"compatible triples "<<triples<<"\ncompatible quadruples 0\n";
    return 0;
}
