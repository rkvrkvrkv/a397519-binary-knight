// Join a simultaneous-growth pair of rows with a second such pair
// whose two designated labels are reversed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Row=array<int,10>;
using Column=array<Row,4>;
int direction(int a,int b) {
    if(!(a&~b)) return 1;
    if(!(b&~a)) return -1;
    return 0;
}
int main() {
    vector<pair<Row,Row>> pairs[11];
    int n;
    while(cin>>n) {
        if(n<9 || n>10) return 1;
        Row a{},b{};
        for(int i=0;i<n;++i) if(!(cin>>a[i])) return 1;
        for(int i=0;i<n;++i) if(!(cin>>b[i])) return 1;
        pairs[n].emplace_back(a,b);
    }
    for(n=9;n<=10;++n) {
        uint64_t count=0,comparisons=0,passed=0;
        auto inspect=[&](const Column& G) {
            ++count;
            Row mate;mate.fill(-1);
            for(int x=0;x<n;++x) for(int y=0;y<x;++y) {
                int u=direction(G[0][x],G[0][y]);
                int v=direction(G[2][x],G[2][y]);
                if(bool(u)!=bool(v)) return;
                if(!u) continue;
                // The first enumeration already enforced simultaneous
                // comparability within each pair of rows.
                if(u+v+direction(G[1][x],G[1][y])+direction(G[3][x],G[3][y])) return;
                if(mate[x]!=-1 || mate[y]!=-1) return;
                mate[x]=y; mate[y]=x;
            }
            ++comparisons;
            Column F{};
            for(int i=0;i<4;++i) for(int x=0;x<n;++x) for(int a=0;a<7;++a)
                if((G[i][x]>>a)&1) F[i][a]|=1<<x;

            // For a defect c at label x in row h, there must be a co-answer
            // a at x in row i. Any common label d allowing a and c is the
            // unique mate of x and strictly enlarges both slices.
            for(int h=0;h<4;++h) for(int i=0;i<4;++i) if(i/2!=h/2)
            for(int c=0;c<7;++c) {
                int covered=F[h][c];
                for(int a=0;a<7;++a) {
                    int both=F[h][c]&F[i][a];
                    if(!both) { covered|=F[i][a];continue; }
                    if(both&(both-1)) continue;
                    int d=__builtin_ctz(both),x=mate[d];
                    if(x>=0 && direction(G[h][x],G[h][d])==1 &&
                               direction(G[i][x],G[i][d])==1)
                        covered|=F[i][a]&(1<<x);
                }
                if(covered!=(1<<n)-1) return;
            }
            ++passed;
        };
        for(auto [a,b]:pairs[n]) for(auto [c,d]:pairs[n]) {
            Column G{a,b,{},{}};
            Row p; iota(p.begin(),p.end(),0);
            swap(p[0],p[1]);
            do {
                for(int j=0;j<n;++j) {
                    G[2][j]=c[p[j]];
                    G[3][j]=d[p[j]];
                }
                inspect(G);
            } while(next_permutation(p.begin()+2,p.begin()+n));
        }
        cout<<n<<" labels: "<<count<<" alignments, "<<comparisons
            <<" compatible comparisons, "<<passed<<" survivors\n";
        if(passed) return 2;
    }
}

