// Check the (2,3,3) domain lemma in Bell-Three-Inputs.
// c++ -std=c++17 -O3 three_233.cpp -o three_233 && ./three_233
// All arithmetic is integral. Standard headers only.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

constexpr int n = 18, count = 1 << n, full = count - 1;
using Mask = int;
using Image = std::array<int, n>;
using Cut = std::pair<Mask, Mask>;
int size(Mask a) { return std::bitset<n>(a).count(); }
Mask permute(Mask a, const Image &image) {
    Mask b=0;
    for (int i=0;i<n;++i) if ((a>>i)&1) b |= 1<<image[i];
    return b;
}

bool spans(Mask a) {
    // Words are numbered x + 2y + 6z. Work modulo seven.
    int basis[6][6]{}, rank=0;
    for (int t=0;t<n;++t) if ((a>>t)&1) {
        int x=t%2,y=t/2%3,z=t/6;
        int v[]={1,x,y==1,y==2,z==1,z==2};
        for (int j=0;j<6;++j) if (v[j]) {
            if (!basis[j][j]) {
                if (++rank==6) return true;
                for (int k=j;k<6;++k) basis[j][k]=v[k];
                break;
            }
            int u=v[j], w=basis[j][j];
            for (int k=j;k<6;++k)
                v[k]=(w*v[k]+49-u*basis[j][k])%7;
        }
    }
    return false;
}

std::vector<Image> symmetries() {
    std::vector<Image> result;
    std::array<int,3> a={0,1,2}, b={0,1,2};
    do {
        do {
            for (int bit=0;bit<2;++bit) for (int flip=0;flip<2;++flip) {
                Image image;
                for (int t=0;t<n;++t) {
                    int y=a[t/2%3],z=b[t/6];
                    if (flip) std::swap(y,z);
                    image[t]=(bit^(t%2))+2*y+6*z;
                }
                result.push_back(image);
            }
        } while (std::next_permutation(b.begin(),b.end()));
    } while (std::next_permutation(a.begin(),a.end()));
    return result;
}

bool possible_tie(Mask a) {
    if (size(a)>4) return false;
    int x=0,y=0,z=0;
    for (int t=0;t<n;++t) if ((a>>t)&1) {
        x |= 1<<(t%2);
        y |= 1<<(t/2%3);
        z |= 1<<(t/6);
    }
    return size(x)==1 && size(y)<=2 && size(z)<=2;
}

std::vector<Cut> comparisons(const std::vector<Image> &group) {
    // A cut is (strict lower part, zero part). A and B have at
    // least seven vertices each. This prunes the range of levels.
    std::set<Cut> sorted, all;
    for (int x=0;x<=18;++x)
    for (int y=0;y<=18;++y) for (int Y=y;Y<=18;++Y)
    for (int z=0;z<=18;++z) for (int Z=z;Z<=18;++Z) {
        Mask level[55]{};
        int f[]={0,y,Y}, g[]={0,z,Z};
        for (int t=0;t<n;++t)
            level[x*(t%2)+f[t/2%3]+g[t/6]] |= 1<<t;
        Mask below=0;
        for (Mask on:level) if (on) {
            if (size(below|on)>=7 && size(below)<=11 && possible_tie(on))
                sorted.emplace(below,on);
            below|=on;
            if (7<=size(below) && size(below)<=11)
                sorted.emplace(below,0);
        }
    }
    for (auto [below,on]:sorted) for (const Image &h:group)
        all.emplace(permute(below,h),permute(on,h));
    return {all.begin(),all.end()};
}

using Flags = std::bitset<count>;
using Graph = std::vector<std::vector<Mask>>;

Graph graph(const std::vector<Image> &group,const std::vector<Cut> &cuts,
            const Flags &large) {
    Flags seen;
    Graph adj(count);
    int orbits=0;
    for (Mask a=0;a<count;++a) if (large[a]&&!seen[a]) {
        ++orbits;
        Flags found;
        std::vector<Mask> other;
        for (auto [below,on]:cuts) if ((a&(below|on))==a) {
            Mask common=a&on, above=full^(below|on);
            if (size(above|common)<7) continue;
            for (Mask r=above; r; r=(r-1)&above) {
                Mask b=r|common;
                if (large[b]&&!found[b]) {
                    found.set(b);
                    other.push_back(b);
                }
            }
        }
        // Only the smallest representative needs a fresh cut search.
        // Store the graph on ALL masks, with edges to larger masks.
        for (const Image &h:group) {
            Mask b=permute(a,h);
            if (seen[b]) continue;
            seen.set(b);
            for (Mask othermask:other) {
                Mask v=permute(othermask,h);
                if (v>b) adj[b].push_back(v);
            }
        }
    }
    std::cout<<"orbits "<<orbits<<"\n";
    return adj;
}

int main() {
    Flags large;
    for (Mask a=0;a<count;++a) if (7<=size(a)&&size(a)<=15&&spans(a))
        large.set(a);
    auto group=symmetries();
    auto cuts=comparisons(group);
    std::cout<<"permutations "<<group.size()
             <<"\nspanning masks of sizes 7 through 15 "<<large.count()
             <<"\nordered cuts "<<cuts.size()<<"\n";
    auto adj=graph(group,cuts,large);
    std::uint64_t edges=0, triples=0;
    Flags at_a, at_ab;
    for (Mask a=0;a<count;++a) {
        edges+=adj[a].size();
        for (Mask b:adj[a]) at_a.set(b);
        for (Mask b:adj[a]) {
            std::vector<Mask> common;
            for (Mask c:adj[b]) if (at_a[c]) {
                common.push_back(c);
                at_ab.set(c);
            }
            triples+=common.size();
            for (Mask c:common) for (Mask d:adj[c]) if (at_ab[d]) {
                std::cout<<"quadruple "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";
                return 1;
            }
            for (Mask c:common) at_ab.reset(c);
        }
        for (Mask b:adj[a]) at_a.reset(b);
    }
    std::cout<<"compatible pairs "<<edges<<"\ncompatible triples "<<triples
             <<"\ncompatible quadruples 0\n";
    return 0;
}
