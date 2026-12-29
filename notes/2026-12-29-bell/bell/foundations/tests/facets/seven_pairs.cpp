// Two rows with a simultaneous strict inclusion at a designated pair of labels.
// C++17. Outputs two 7-bit slices per label, with the two special labels first.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;

using Bits = uint64_t;
using Matrix = array<int,7>;
using Profiles = array<Bits,7>;
using Label = pair<int,int>;
using List = vector<Label>;
constexpr int A=3, B=12, C=112;
int size_of(int a) { return __builtin_popcount(static_cast<unsigned>(a)); }
bool contains(int g,int i) { return (g>>i)&1; }
bool admissible(int g) {
    return 2<=size_of(g) && size_of(g)<=4 && (g&C) && (g&A)!=A;
}

// Return 0 for incomparable projections, 1 for a possible matched pair,
// and -1 for a violation of the size and comparability conditions.
int relation(Label x,Label y) {
    auto compare=[](int a,int b) {
        if(a==b) return -1;
        if((a&~b) && (b&~a)) return 0;
        return abs(size_of(a)-size_of(b))==2 ? 1 : -1;
    };
    int p=compare(x.first,y.first), q=compare(x.second,y.second);
    return p==q ? p : -1;
}

struct Enumeration {
    Matrix M;
    List labels{{A,A},{A|B,A|B}};

    // Test whether the new label can be adjoined, updating the bit mask
    // of labels which already have a comparable partner.
    bool extend(Label x,Bits& matched) const {
        if(labels.size()>=35) return false; // Sperner bound
        Bits bit=Bits(1)<<labels.size();
        for(size_t j=0;j<labels.size();++j) {
            int rel=relation(x,labels[j]);
            if(rel<0) return false;
            if(rel==1) {
                Bits pairmask=bit|(Bits(1)<<j);
                if(matched&pairmask) return false;
                matched|=pairmask;
            }
        }
        return true;
    }

    // The chosen labels must reconstruct M and have incomparable profiles.
    // Every extra pair growing in both rows needs a private co-occurrence
    // for each answer gained on passage to the large label.
    void check() const {
        Profiles left{},right{};
        Matrix actual{};
        for(size_t t=0;t<labels.size();++t) {
            auto [a,b]=labels[t];
            for(int i=0;i<7;++i) {
                if(contains(a,i)) { left[i]|=Bits(1)<<t; actual[i]|=b; }
                if(contains(b,i)) right[i]|=Bits(1)<<t;
            }
        }
        if(actual!=M) return;
        for(int i=0;i<7;++i) for(int j=0;j<7;++j) if(i!=j)
            if(!(left[i]&~left[j]) || !(right[i]&~right[j])) return;
        for(auto [a,b]:labels) for(size_t t=0;t<labels.size();++t) {
            auto [c,d]=labels[t];
            if(a==c || (a&~c) || (b&~d)) continue;
            for(int i=0;i<7;++i) {
                if(contains(c&~a,i)) {
                    bool found=false;
                    for(int j=0;j<7;++j) if(contains(b,j) &&
                             (left[i]&right[j])==(Bits(1)<<t)) found=true;
                    if(!found) return;
                }
                if(contains(d&~b,i)) {
                    bool found=false;
                    for(int j=0;j<7;++j) if(contains(a,j) &&
                             (right[i]&left[j])==(Bits(1)<<t)) found=true;
                    if(!found) return;
                }
            }
        }
        for(auto [a,b]:labels) cout<<a<<' '<<b<<' ';
        cout<<'\n';
    }

    // Branch over subsets of maximal rectangles. Each 4-by-4 rectangle
    // may additionally admit ONE nonmaximal label, a 2-by-2 subrectangle.
    void walk(List options,Bits matched) {
        while(!options.empty()) {
            size_t bound=labels.size()+options.size();
            for(auto [a,b]:options) bound+=size_of(a)==4 && size_of(b)==4;
            if(bound<9) return;
            Label x=options.back();
            options.pop_back();
            Bits m=matched;
            if(!extend(x,m)) continue;
            labels.push_back(x);
            List remaining;
            for(Label e:options) {
                Bits temp=m;
                if(extend(e,temp)) remaining.push_back(e);
            }
            walk(remaining,m);
            if(m==matched && size_of(x.first)==4 && size_of(x.second)==4) {
                for(int a=x.first;a;a=(a-1)&x.first) if(size_of(a)==2 && admissible(a))
                for(int b=x.second;b;b=(b-1)&x.second) if(size_of(b)==2 && admissible(b)) {
                    Bits with_small=m;
                    if(!extend({a,b},with_small)) continue;
                    labels.emplace_back(a,b);
                    walk(remaining,with_small);
                    labels.pop_back();
                }
            }
            labels.pop_back();
        }
        if(labels.size()>=9) check();
    }

    void run() {
        Matrix T{};
        for(int i=0;i<7;++i) {
            if(!(M[i]&C) || size_of(M[i])<3 || M[i]==127) return;
            for(int j=0;j<7;++j) if(contains(M[i],j)) T[j]|=1<<i;
        }
        for(int r:T) if(!(r&C) || size_of(r)<3 || r==127) return;
        List maximal;
        int common[128];common[0]=127;
        for(int a=1;a<128;++a) {
            int b=common[a]=common[a&(a-1)]&M[__builtin_ctz(a)];
            if(!admissible(a) || !admissible(b)) continue;
            int both=127;
            for(int j=0;j<7;++j) if(contains(b,j)) both&=T[j];
            if(both==a) maximal.emplace_back(a,b);
        }
        // Each of the two answers gained in either row at the designated
        // pair has a witness among the two small answers opposite it.
        // Forbid co-occurrence of that pair on every additional label.
        for(int z=0;z<16;++z) {
            int allow_left[2]={(z&3)<<2, B^((z&3)<<2)};
            int allow_right[2]={z&B, B^(z&B)};
            List options;
            Matrix cover{15,15,15,15,0,0,0};
            int bound=2;
            for(auto [a,b]:maximal) {
                if((b&A) && (a&B&~allow_left[b&1 ? 0:1])) continue;
                if((a&A) && (b&B&~allow_right[a&1 ? 0:1])) continue;
                for(int j=0;j<7;++j) if(contains(a,j)) cover[j]|=b;
                options.emplace_back(a,b);
                bound+=1+(size_of(a)==4 && size_of(b)==4);
            }
            if(bound>=9 && cover==M) walk(options,3);
        }
    }
};

int main() {
    // M is the union of the allowed rectangles. Its 4-by-4 corner is full.
    // Each 2-by-3 corner from A to C has nonempty disjoint row supports.
    // The two such corners admit independent normalizations.
    for(int s=0;s<4;++s) {
        Matrix base{31,47,15,15,1,2,0};
        if(s&1) base[1]|=64;
        if(s&2) base[6]|=2;
        for(int v=0;v<(1<<21);++v) {
            Enumeration p;
            p.M=base;
            p.M[2]|=(v&7)<<4;
            p.M[3]|=((v>>3)&7)<<4;
            p.M[4]|=((v>>6)&31)<<2;
            p.M[5]|=((v>>11)&31)<<2;
            p.M[6]|=((v>>16)&31)<<2;
            p.run();
        }
    }
}

