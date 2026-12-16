// Independent Gray-code recount of the 36 x 128 matrix recorded in enumerator.txt.
// g++ -O3 -std=c++17 -march=native -fopenmp gray.cpp -o gray && OMP_NUM_THREADS=5 ./gray
#include <iostream>
#include <fstream>
#include <array>
#include <cstdint>
#include <string>
#include <stdexcept>
using u64 = std::uint64_t;
int main() {
    std::ifstream in("enumerator.txt");
    u64 left[36],right[36];
    char key;
    for (int j=0; j<36; j++) {
        std::string bits;
        if (!(in>>key>>bits) || key!='G' || bits.size()!=32) return 1;
        left[j]=std::stoull(bits.substr(0,16),nullptr,16);
        right[j]=std::stoull(bits.substr(16),nullptr,16);
    }
    std::array<u64,129> freq{};
    #pragma omp parallel
    {
        std::array<u64,129> bins{};
        #pragma omp for
        for (int slice=0;slice<256;++slice) {
            u64 a=0,b=0;
            for (int high=0; high<8; ++high) if ((slice>>high)&1) {
                a^=left[high]; b^=right[high];
            }
            ++bins[__builtin_popcountll(a)+__builtin_popcountll(b)];
            for (unsigned t=1;t<(1u<<28);++t) {
                int k=8+__builtin_ctz(t);
                a^=left[k]; b^=right[k];
                ++bins[__builtin_popcountll(a)+__builtin_popcountll(b)];
            }
        }
        #pragma omp critical
        for (int i=0;i<=128;i++) freq[i]+=bins[i];
    }
    u64 total=0;
    for (int j=0;j<=128;j++) {
        int w; u64 count;
        if (!(in>>key>>w>>count) || key!='A' || w!=j || count!=freq[j]) return 2;
        total+=count;
    }
    if(total!=(1ULL<<36)) return 3;
    std::cout<<"Gray-code recount matched all 129 bins over "<<total<<" messages.\n";
}
