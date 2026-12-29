// Exact bivariate matrix-positivity checker. Coefficients multiply t^i(1-t)^(n-i).
// g++ -O3 -std=c++17 bern.cpp -lgmpxx -lgmp -o bern
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>
#include <iostream>
using Z=mpz_class;
struct Mat {
 int n,m;
 std::vector<Z> a;
 Mat(int n,int m):n(n),m(m),a(n*m) {}
 Z &at(int i,int j){return a[i*m+j];}
 bool positive(){return std::all_of(a.begin(),a.end(),[](auto &x){return x>=0;});}
 void read(){for(auto &x:a) if(!(std::cin>>x))throw std::runtime_error("short input");}
 void square_add(Mat &b,bool neg) {
   for(int i=0;i<n;++i)for(int j=0;j<m;++j)if(at(i,j)!=0){
    for(int k=0;k<n;++k)for(int l=0;l<m;++l){
      if(neg)mpz_submul(b.at(i+k,j+l).get_mpz_t(),at(i,j).get_mpz_t(),at(k,l).get_mpz_t());
      else mpz_addmul(b.at(i+k,j+l).get_mpz_t(),at(i,j).get_mpz_t(),at(k,l).get_mpz_t());
    }
   }
 }
 // Repeated prefix sums produce sum_{j<=i} binom(n-j,i-j) a_j, n=degree.
 // Then multiply by 2^(n-i) to clear the dyadic denominator.
 Mat half(bool row,bool right) const{
   Mat b=*this;
   int size=row?n:m, stride=row?m:1, reps=row?m:n;
   for(int r=0;r<reps;r++){
     int start=(row?r:r*m)+(right?(size-1)*stride:0);
     int step=right?-stride:stride;
     for(int end=size;end>=2;--end)for(int i=1,pos=start+step;i<end;++i,pos+=step)
       b.a[pos]+=b.a[pos-step];
     for(int i=0;i<size;++i)b.a[start+i*step]<<=size-1-i;
   }
   return b;
 }
};
int leaves=0,maxdepth=0;
void solve(Mat &H,Mat &G,int dep){
 if(H.positive() && G.positive()){++leaves;maxdepth=std::max(maxdepth,dep);return;}
 if(dep>=16)throw std::runtime_error("depth exceeded");
 for(int i=0;i<(H.n==1?1:2);i++){
  Mat H1=H.half(true,i),G1=G.half(true,i);
  for(int j=0;j<2;j++){
   Mat H2=H1.half(false,j),G2=G1.half(false,j);
   solve(H2,G2,dep+1);
  }
 }
}

// Determinant by exact Kronecker substitution. Each coefficient of a product is
// the sum of at most n*m terms. As n,m<=150, 20 extra bits are enough for
// all three squares, including signs and a half-radix centering bias.
using Word=std::uint64_t;
void packed(Mat &H,Mat &X,Mat &Y,Mat &G){
 size_t bits=0;
 for(auto M:{&H,&X,&Y})for(const auto &q:M->a)bits=std::max(bits,mpz_sizeinbase(q.get_mpz_t(),2));
 size_t stride=(2*bits+20+63)/64,total=stride*G.a.size();
 std::vector<Word> v(total,0);
 auto num=[&](){Z p;mpz_import(p.get_mpz_t(),total,-1,sizeof(Word),0,0,v.data());return p;};
 for(size_t i=0;i<G.a.size();++i)v[(i+1)*stride-1]=Word(1)<<63;
 Z result=num();
 for(auto M:{&H,&X,&Y}){
  Z p=0;
  for(int s:{1,-1}){
   std::fill(v.begin(),v.end(),0);
   for(int i=0;i<M->n;++i)for(int j=0;j<M->m;++j){
    auto &q=M->at(i,j);
    if(sgn(q)==s)mpz_export(v.data()+stride*(G.m*i+j),nullptr,-1,sizeof(Word),0,0,q.get_mpz_t());
   }
   p+=s*num();
  }
  if(M==&H)result+=p*p;else result-=p*p;
 }
 if(result<0 || mpz_sizeinbase(result.get_mpz_t(),2)>64*total)throw std::runtime_error("packing overflow");
 std::fill(v.begin(),v.end(),0);
 mpz_export(v.data(),nullptr,-1,sizeof(Word),0,0,result.get_mpz_t());
 Z bias=Z(1)<<(64*stride-1);
 for(size_t i=0;i<G.a.size();++i){
  auto &z=G.a[i];
  mpz_import(z.get_mpz_t(),stride,-1,sizeof(Word),0,0,v.data()+i*stride);
  z-=bias;
 }
}
int main(int argc,char**){
 int n,m;
 if(!(std::cin>>n>>m) || n<=0||m<=0||n>150||m>150)return 2;
 Mat H(n,m),X(n,m),Y(n,m),G(2*n-1,2*m-1);
 H.read();X.read();Y.read();
 if(argc>1)packed(H,X,Y,G);else{H.square_add(G,false);X.square_add(G,true);Y.square_add(G,true);}
 solve(H,G,0);
 std::cout<<leaves<<' '<<maxdepth<<'\n';
}
