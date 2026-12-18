// Second exact enumeration for the two base-4 digits 2,3.
// Uses only a lower bound for a common divisor, no parity or digit-prefix tests.
// g++ -O3 -std=c++17 check_groups.cpp -o groups && ./groups 21
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif
using namespace std;
using Z=uint64_t;
using I=uint32_t;
using Factorization=vector<pair<Z,int>>;

static vector<I> prime_list(I limit) {
    vector<bool> sieve(limit,true);
    vector<I> out;
    for(I i=2;i<limit;i++)if(sieve[i]){
        out.push_back(i);
        for(I j=i+i;j<limit;j+=i)sieve[j]=false;
    }
    return out;
}

static void record(const Factorization &fac,size_t i,Z g,I index,
                   int k,vector<Z> &records) {
    if(i==fac.size()){
        if(g>=(Z(1)<<(k-1)))records.push_back((g<<k)|index);
        return;
    }
    auto [p,e]=fac[i];
    for(int j=0;j<=e;j++){
        record(fac,i+1,g,index,k,records);
        if(j<e)g*=p;
    }
}

static void run(int k,bool emit) {
    const I n=I(1)<<k;
    const auto primes=prime_list(n);
    vector<Z> words(n),records;
    records.reserve(Z(n)*20);
    Factorization fac;
    for(I i=0;i<n;++i){
        Z v=0;
        for(int j=k-1;j>=0;--j)v=v*4+2+((i>>j)&1);
        words[i]=v;
        fac.clear();
        for(Z p:primes){
            if(p*p>v)break;
            if(v%p==0){
                int e=0;
                do{v/=p;++e;}while(v%p==0);
                fac.emplace_back(p,e);
            }
        }
        if(v>1)fac.emplace_back(v,1);
        // All large divisors, even and odd. A record occupies at most 3k bits.
        record(fac,0,1,i,k,records);
    }
    sort(records.begin(),records.end());
    vector<tuple<I,I,I,I>> edges;
    for(size_t a=0,b;a<records.size();a=b){
        const Z g=records[a]>>k;
        b=a+1;
        while(b<records.size() && (records[b]>>k)==g)++b;
        for(size_t l=a;l<b;l++)for(size_t h=l+1;h<b;h++){
            I i=records[h]&(n-1),j=records[l]&(n-1);
            Z p=words[i]/g,q=words[j]/g;
            assert(p>q&&p<2*n&&words[i]==g*p&&words[j]==g*q);
            if(gcd(p,q)==1)edges.emplace_back(p,q,i,j);
        }
    }
    vector<Z>().swap(records);
    sort(edges.begin(),edges.end());
    map<__uint128_t,set<pair<Z,Z>>> reps;
    for(size_t a=0,b;a<edges.size();a=b){
        const auto [p,q,ii,jj]=edges[a];
        b=a+1;
        while(b<edges.size() && get<0>(edges[b])==p && get<1>(edges[b])==q)++b;
        for(size_t i=a;i<b;++i)for(size_t j=i+1;j<b;++j){
            Z x=words[get<2>(edges[j])],y=words[get<3>(edges[j])];
            Z u=words[get<2>(edges[i])],v=words[get<3>(edges[i])];
            __uint128_t prod=__uint128_t(x)*v;
            assert(x>u&&y>v&&prod==__uint128_t(y)*u);
            reps[prod].emplace(v,x);
            reps[prod].emplace(min(y,u),max(y,u));
        }
    }
    Z loss=0,c=0,mx=1;
    for(const auto &item:reps){
        Z r=item.second.size();
        assert(r>=2);
        loss+=r-1;c+=r*(r-1)/2;mx=max(mx,r);
        if(emit)for(auto [x,y]:item.second)cerr<<k<<','<<x<<','<<y<<'\n';
    }
    Z count=Z(n)*(n+1)/2;
    cout<<k<<','<<n<<','<<count<<','<<count-loss<<','<<loss<<','<<c<<','<<mx<<endl;
}
int main(int argc,char **argv){
    int stop=argc>1?atoi(argv[1]):21;
    assert(1<=stop&&stop<=21);
    cout<<"k,N,unordered,distinct,loss,collisions,max_multiplicity"<<endl;
    for(int k=1;k<=stop;k++)run(k,argc>2);
}
