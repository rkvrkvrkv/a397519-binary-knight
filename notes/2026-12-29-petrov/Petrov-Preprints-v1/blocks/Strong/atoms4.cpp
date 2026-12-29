#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// Minimal nonempty zero-sum multisets of vectors p - j for partitions j of 4.
// The optional argument --reverse repeats the proof with the opposite type order.
using Vec = std::array<int,4>;
using Mask = std::uint64_t;
Vec add(Vec a, Vec b) {
    for (int i=0;i<4;i++) a[i]+=b[i];
    return a;
}
int dot(Vec a, Vec b) {
    int t=0;
    for (int i=0;i<4;i++) t+=a[i]*b[i];
    return t;
}
// Every submultiset visited has length <= 40, all coordinates in [-120,120].
// The fourth coordinate is minus the sum of the first three.
int code(Vec x) { return x[0]+256*(x[1]+256*x[2]); }
constexpr int half=1<<23;
unsigned char present[2*half];

struct Proof {
    std::vector<Vec> types;
    std::vector<int> chosen;
    void (*emit)(const std::vector<int>&)=nullptr;
    std::vector<int> sums;
    std::uint64_t nodes=0, atoms=0;
    int longest=0, depth=0;
    std::array<unsigned,41> hist{};
    void visit(Vec s, Mask allowed, int n) {
        ++nodes;
        depth=std::max(depth,n);
        // Remove a type if appending it gives a zero subsum.
        // Count that completion precisely when the entire new sum is zero.
        for (int i=0;i<int(types.size());i++) {
            Mask bit=Mask(1)<<i;
            if (!(allowed&bit) || !present[half-code(types[i])]) continue;
            if (add(s,types[i])==Vec{}) {
                if (emit) { chosen.push_back(i); emit(chosen); chosen.pop_back(); }
                ++atoms;
                ++hist.at(n+1);
                longest=std::max(longest,n+1);
            }
            allowed^=bit;
        }
        // Every completion needs a type with negative dot product against s.
        // Use the least eligible type actually occurring in that completion.
        for (int i=0;i<int(types.size());i++) {
            Mask bit=Mask(1)<<i;
            if (!(allowed&bit) || (n && dot(s,types[i])>=0)) continue;
            if (n>=39) throw std::runtime_error("unresolved branch, no bound certified");
            int len=int(sums.size()), shift=code(types[i]);
            for (int k=0;k<len;k++) {
                int t=sums[k]+shift;
                if (!present[half+t]) {
                    present[half+t]=1;
                    sums.push_back(t);
                }
            }
            chosen.push_back(i);
            visit(add(s,types[i]),allowed,n+1);
            chosen.pop_back();
            while (int(sums.size())!=len) {
                present[half+sums.back()]=0;
                sums.pop_back();
            }
            allowed^=bit;
        }
    }
    void run(std::string partition,int expected,int count,bool rev) {
        Vec j{};
        for (int i=0;i<int(partition.size());i++) j[i]=partition[i]-'0';
        for (int a=0;a<=4;a++) for (int b=0;b<=4-a;b++)
        for (int c=0;c<=4-a-b;c++) {
            Vec p={a,b,c,4-a-b-c};
            bool valid=true;
            for (int i=0;i<4;i++) {
                if (!j[i] && p[i]) valid=false;
                p[i]-=j[i];
            }
            if (valid) types.push_back(p);
        }
        if (rev) std::reverse(types.begin(),types.end());
        sums.push_back(0);
        present[half]=1;
        visit({},(Mask(1)<<types.size())-1,0);
        if (longest!=expected || atoms!=unsigned(count))
            throw std::runtime_error("unexpected counts");
        std::cout << partition << "  nodes=" << nodes << "  max_prefix=" << depth
                  << "  atoms=" << atoms << "  max_length=" << longest << "\n";
        std::cout << "counts by length";
        for (int n=1;n<=longest;n++) std::cout << " " << hist[n];
        std::cout << "\n";
    }
};
#ifndef ATOMS4_LIBRARY
int main(int argc,char** argv) {
    bool rev=argc>1 && std::string(argv[1])=="--reverse";
    Proof().run("4",1,1,rev);
    Proof().run("31",4,4,rev);
    Proof().run("22",3,5,rev);
    Proof().run("211",12,196,rev);
    Proof().run("1111",36,256524,rev);
}

#endif
