// Optional acceleration of the power to Bernstein transform and recursion.
// g++ -O3 -std=c++17 -shared -fPIC fast_exact.cpp -o exact.so -lgmpxx -lgmp
#include <gmpxx.h>
#include <sstream>
#include <string>
#include <array>
#include <memory>
#include <climits>
#include <algorithm>
using Z=mpz_class;
using U=unsigned long;
constexpr int N=32;
static_assert(sizeof(U)*CHAR_BIT >= 64);
using V=std::array<Z,6>;
struct Block {V p[N+1][N+1];};
using B=std::unique_ptr<Block>;
U choose_[N+1][N+1]={};
bool ge(const Z& a,const Z& b){
 if(b<0)return a>=0 && a*a>=2*b*b;
 return a>=0 || a*a<=2*b*b;
}
bool ok(const V& v) {
 const auto& [a,b,c,d,e,f]=v;
 return ge(a,b)&&ge(a*a-c*c-e*e+2*(b*b-d*d-f*f),2*(a*b-c*d-e*f));
}
// Transform last index, then transpose. For subdivision apply the same
// transform to unnormalized Bernstein controls with the factor 2^(N-i).
B transform(const Block& b,bool subdivision,bool right) {
 auto z=std::make_unique<Block>();
 for(int j=0;j<=N;j++)for(int i=0;i<=N;i++) {
   V& v=z->p[right?N-i:i][j]; 
   for(int k=0;k<=i;k++){
    const V& w=b.p[j][right?N-k:k];
    U m=choose_[N-k][i-k]<<(subdivision?N-i:0);
    for(int u=0;u<6;u++)mpz_addmul_ui(v[u].get_mpz_t(),w[u].get_mpz_t(),m);
   }
 }
 return z;
}
bool walk(const Block& b,int depth,int* out) {
 for(auto &row:b.p)for(auto &u:row)if(!ok(u)) {
   if(depth>=36)return false;
   for(bool side:{false,true})if(!walk(*transform(b,true,side),depth+1,out))return false;
   return true;
 }
 ++out[0]; out[1]=std::max(out[1],depth);
 return true;
}
extern "C" int solve(const char *data,int* out){
 for(int i=0;i<=N;i++){
   choose_[i][0]=choose_[i][i]=1;
   for(int j=1;j<i;j++)choose_[i][j]=choose_[i-1][j]+choose_[i-1][j-1];
 }
 std::istringstream input(data);
 auto b=std::make_unique<Block>();
 for(int k=0;k<6;k++)for(int i=0;i<=N;i++)for(int j=0;j<=N;j++){
  std::string t;
  if(!(input>>t)||mpz_set_str(b->p[i][j][k].get_mpz_t(),t.c_str(),16)!=0)return -1;
 }
 std::string extra; if(input>>extra)return -1;
 out[0]=out[1]=0;
 return walk(*transform(*transform(*b,false,false),false,false),0,out)?1:0;
}
