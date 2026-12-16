// Exact enumerator for the 36 x 128 generator in the finite example.
// g++ -O3 -std=c++17 -march=native -fopenmp enumerate.cpp -o enumerate
// OMP_NUM_THREADS=5 ./enumerate > enumerator.txt
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <array>
#include <algorithm>
#ifdef _OPENMP
#include <omp.h>
#endif
using u64=std::uint64_t;
struct vec {u64 lo,hi;};
static vec plusmod(vec a,vec b){return {a.lo^b.lo,a.hi^b.hi};}
u64 splitmix(u64& state){
  u64 z=(state+=0x9e3779b97f4a7c15ULL);
  z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
  z=(z^(z>>27))*0x94d049bb133111ebULL;
  return z^(z>>31);
}
int main(){
  constexpr int k=36, a=12, b=k-a;
  u64 state=0x20261216c0de0087ULL;
  vec row[k];
  for(int i=0;i<k;i++){
    row[i]={splitmix(state),splitmix(state)};
    printf("G %016llx%016llx\n",(unsigned long long)row[i].hi,(unsigned long long)row[i].lo);
  }
  std::fflush(stdout);
  std::vector<vec> sub(1<<a);
  for(unsigned j=1;j<sub.size();++j)
    sub[j]=plusmod(sub[j&(j-1)],row[__builtin_ctz(j)]);
  std::array<u64,129> counts{};
  #pragma omp parallel
  {
    alignas(128) std::array<u64,129> local{};
    #pragma omp for schedule(static)
    for(unsigned i=0;i<(1u<<b);++i){
      vec v{0,0};
      for(unsigned j=i;j;j&=j-1) v=plusmod(v,row[a+__builtin_ctz(j)]);
      for(auto w:sub) {
        ++local[__builtin_popcountll(v.lo^w.lo)+__builtin_popcountll(v.hi^w.hi)];
      }
    }
    #pragma omp critical
    for(int j=0;j<=128;++j)counts[j]+=local[j];
  }
  u64 n=0;
  for(int j=0;j<=128;++j){
    printf("A %d %llu\n",j,(unsigned long long)counts[j]);
    n+=counts[j];
  }
  return (counts[0]==1 && n==(1ULL<<k)) ? EXIT_SUCCESS : EXIT_FAILURE;
}
