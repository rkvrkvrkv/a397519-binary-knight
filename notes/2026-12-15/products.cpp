// Unordered products, including squares, of the base-four digit set {2,3}.
// c++ -std=c++17 -O3 -fopenmp products.cpp -o products
// OMP_NUM_THREADS=3 ./products 15          (16 is supported but slower)
// Each pair belongs to just one bucket, determined by its product mod 1024.
// No hashing of full products. Sorting each bucket gives exact multiplicities.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <utility>
#include <stdexcept>
using U = std::uint64_t;
struct Counts {
    U pairs=0, unique=0, multiple=0, max_mult=0, first=0;
};
int main(int argc, char **argv) {
    const int limit=argc>1 ? std::atoi(argv[1]) : 12;
    if(limit<1 || limit>16) throw std::invalid_argument("choose k in [1,16]");
    std::cout << "k,size,unordered_with_squares,distinct,loss,repeated_values,max_multiplicity,least_repeated_product\n";
    std::vector<U> v{0};
    for(int k=1; k<=limit; ++k){
        std::vector<U> next;
        for(U x:v){ next.push_back(4*x+2); next.push_back(4*x+3); }
        v.swap(next);
        int n=(int)v.size(), stride=std::min(n,32);
        std::vector<std::vector<std::pair<int,int>>> buckets(1024);
        for(int i=0;i<stride;++i)
            for(int j=0;j<stride;++j)
                buckets[(v[i]*v[j])%1024].emplace_back(i,j);
        std::vector<Counts> parts(1024);
        #pragma omp parallel for schedule(dynamic)
        for(int key=0;key<1024;++key){
            std::vector<U> a;
            a.reserve((U)buckets[key].size()*(n/stride)*(n/stride+1)/2);
            for(auto ij:buckets[key])
                for(int i=ij.first;i<n;i+=stride)
                    for(int j=i-ij.first+ij.second+(ij.second<ij.first?stride:0); j<n; j+=stride)
                        a.push_back(v[i]*v[j]);
            std::sort(a.begin(),a.end());
            auto& t=parts[key];
            t.pairs=a.size();
            for(size_t i=0,j;i<a.size();i=j){
                for(j=i+1;j<a.size()&&a[j]==a[i];++j){}
                ++t.unique;
                if(j-i>1){++t.multiple; if(!t.first) t.first=a[i];}
                t.max_mult=std::max(t.max_mult,U(j-i));
            }
        }
        Counts c;
        for(auto& t:parts){
            c.pairs+=t.pairs;
            c.unique+=t.unique;
            c.multiple+=t.multiple;
            c.max_mult=std::max(c.max_mult,t.max_mult);
            if(t.first && (!c.first || t.first<c.first)) c.first=t.first;
        }
        if(c.pairs!=U(n)*(n+1)/2) throw std::runtime_error("pair count mismatch");
        std::cout<<k<<','<<n<<','<<c.pairs<<','<<c.unique<<','<<c.pairs-c.unique<<','
                 <<c.multiple<<','<<c.max_mult<<','<<c.first<<std::endl;
    }
}
