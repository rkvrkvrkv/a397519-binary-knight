// Kirill Romashov research project, 18 December 2026. Finite checks only.
// g++ -std=c++17 -O3 check.cpp -o check && ./check 21
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif
using namespace std;
using U = uint64_t;
using Wide = __uint128_t;
using Pair = pair<U,U>;
using Reps = map<Wide,set<Pair>>;
using Sol = vector<Pair>;
using Rec = tuple<U,U,U>; // reduced numerator, denominator, common factor
static U choose2(U n){return n*(n-1)/2;}
static U pow4(int j){return U(1)<<(2*j);}
static U fib(int j){U a=0,b=1;while(j--){U c=a+b;a=b;b=c;}return a;}
static int ord4(U x){assert(x);return __builtin_ctzll(x)/2;}
static int lg4(U p){assert(p);return (63-__builtin_clzll(p))/2;}
static U digit(U n,int i){return (n>>(2*i))&3;}
static vector<U> words(int k){
    vector<U> a{0};
    for(int t=0;t<k;t++){
        vector<U> b;
        for(U x:a){b.push_back(4*x+2);b.push_back(4*x+3);}
        a.swap(b);
    }
    return a;
}
static U paths(int m,int s){
    U a=1;
    for(int j=0;j<min(s,m);j++) a*=fib(2+(m-1-j)/s+1);
    return a;
}
// Check every branch, with the y digits scanned from right to left.
static void tree(const Sol &v,int i,int m,int k,int s,int sign){
    if(v.size()<=1)return;
    assert(i<m);
    Sol w[2];
    for(auto [x,y]:v)w[digit(y,i)-2].push_back({x,y});
    if(!w[0].empty() && !w[1].empty()){
        int j=i+s;
        assert(j<k);
        int a[2]={},fixed=0;
        for(int b:{0,1}){
            set<int> dif, ys;
            for(auto [x,y]:w[b]){dif.insert(int(digit(x,j))-sign*int(digit(y,j)));ys.insert(digit(y,j));}
            assert(dif.size()==1);
            a[b]=*dif.begin();
            fixed+=(ys.size()==1);
        }
        assert(a[0]!=a[1] && fixed>0);
    }
    for(auto &c:w)tree(c,i+1,m,k,s,sign);
}
static U audit(vector<Rec> &rows,int k,Reps &R,U &witnesses){
    U maxM=0;
    sort(rows.begin(),rows.end());
    for(size_t a=0,b;a<rows.size();a=b){
        const auto [p,q,h]=rows[a]; b=a+1;
        while(b<rows.size() && get<0>(rows[b])==p && get<1>(rows[b])==q)++b;
        U M=b-a;maxM=max(maxM,M);
        if(M<2)continue;
        assert((p&1)&&(q&1)&&p>q&&gcd(p,q)==1);
        const int sign=(p-q)%4==0?1:-1;
        const int s=ord4(sign>0?p-q:p+q), m=k-lg4(p);
        assert(1<=s && s<=lg4(p)+1 && m>=1);
        assert(M<=paths(m,s) && M<=fib(k+1));
        Sol sol;
        for(size_t z=a;z<b;z++){U g=get<2>(rows[z]);sol.push_back({g*p,g*q});}
        tree(sol,0,m,k,s,sign);
        witnesses+=choose2(M);
        for(auto [x,y]:sol) for(auto [u,v]:sol)if(x>u){
            assert(Wide(x)*v==Wide(u)*y);
            Pair f=minmax(x,v), e=minmax(u,y);
            assert(f!=e);
            auto &r=R[Wide(x)*v];r.insert(f);r.insert(e);
        }
    }
    return maxM;
}
// Independent complete product table for small k. No divisibility filters.
static void direct(const vector<U>& A,int k,const Reps &expected,vector<Rec>& small){
    vector<Rec> all,restricted;
    vector<tuple<U,U,U>> z;
    assert(k<=11);
    for(U x:A)for(U y:A)if(y<=x){
        z.emplace_back(x*y,y,x);
        if(x==y)continue;
        U g=gcd(x,y),p=x/g,q=y/g;
        all.emplace_back(p,q,g);
        if(p<A.size() && (p&1) && (q&1))restricted.emplace_back(p,q,g);
    }
    sort(restricted.begin(),restricted.end());
    assert(small==restricted);
    sort(z.begin(),z.end());
    Reps by_product,by_ratio;
    for(size_t a=0,b;a<z.size();a=b){
        U n=get<0>(z[a]);b=a+1;
        while(b<z.size()&&get<0>(z[b])==n)b++;
        if(b>a+1)for(size_t i=a;i<b;i++)
            by_product[n].insert({get<1>(z[i]),get<2>(z[i])});
    }
    U witnesses=0;
    audit(all,k,by_ratio,witnesses);
    assert(by_product==expected&&by_ratio==expected);
    U C=0;for(auto &entry:by_product)C+=choose2(entry.second.size());
    // The two ratio witnesses agree precisely when the inner pair is a square.
    U with_square=0;
    for(const auto &[key,rr]:by_product)for(auto [x,y]:rr)
        if(x==y)with_square+=rr.size()-1;
    assert(witnesses==2*C-with_square);
}
static vector<int> primes(int N){
    vector<bool> seen(N);vector<int> P;
    for(int i=3;i<N;i+=2)if(!seen[i]){
        P.push_back(i);if(i<=N/i)for(int j=i*i;j<N;j+=i*2)seen[j]=true;
    }
    return P;
}
static vector<U> divisors(U x,const vector<int>& P,U N){
    while(!(x&1))x>>=1;
    vector<U> d{1};
    for(U f:P){
        if(f*f>x)break;
        if(x%f)continue;
        size_t n=d.size();U a=1;
        do{x/=f;a*=f;for(size_t i=0;i<n;++i)if(d[i]*a<N)d.push_back(d[i]*a);}while(x%f==0);
    }
    if(x>1 && x<N){size_t n=d.size();for(size_t i=0;i<n;i++)if(d[i]*x<N)d.push_back(d[i]*x);}
    return d;
}
static void check(int k,bool emit){
    U N=U(1)<<k;
    vector<vector<U>> W;
    for(int i=0;i<=k;i++)W.push_back(words(i));
    auto P=primes(N);
    const U mask=W[k][0]; // 1010...10, high bit required in every base-four digit
    vector<Rec> small;
    for(U x:W[k]) for(U p:divisors(x,P,N)) if(p>1){
        const U g=x/p;
        const int t=lg4(p),h=k-1-t;
        const U lo=W[h].front(),hi=W[h].back();
        assert(hi-lo<g);
        int cnt[2][24]={};
        for(U u:W[t+1]){
            U base=u*pow4(h); if(base+lo>=x)break;
            U q=(base+lo+g-1)/g,y=q*g;
            if(y>=x || y>base+hi || (y&mask)!=mask || !(q&1) || gcd(p,q)!=1)continue;
            int sign=(p-q)%4==0?1:-1;
            int s=ord4(sign>0?p-q:p+q);
            assert(s>=1 && s<=t+1);
            int c=++cnt[sign>0][s]; assert(c<=(1<<(t+1-s)));
            small.emplace_back(p,q,g);
        }
    }
    U B=0; Reps reps;
    U maxM=audit(small,k,reps,B);
    if(k<=11)direct(W[k],k,reps,small);
    U L=0,C=0,mult=1;
    for(auto &entry:reps){
        if(emit)for(auto [x,y]:entry.second)cerr<<k<<','<<x<<','<<y<<'\n';
        U r=entry.second.size();L+=r-1;C+=choose2(r);mult=max(mult,r);
    }
    assert(L<=C && C<=B && B<=2*C);
    const U known[]={0,0,0,0,0,0,0,1,3,4,19,21,58,68,239,273,832};
    if(k<=16)assert(L==known[k] && mult<=2);
    cout<<k<<','<<N<<','<<N*(N+1)/2<<','<<N*(N+1)/2-L<<','<<L<<','<<C<<','<<B<<','<<mult<<','<<maxM<<','<<small.size()<<endl;
    if(!emit && mult>=3)for(auto &entry:reps)if(entry.second.size()>=3){
        cerr<<"k = "<<k<<", first example with at least three factor pairs:";
        for(auto [x,y]:entry.second)cerr<<" "<<x<<"*"<<y;
        cerr<<endl;break;
    }
}
int main(int argc,char **argv){
    int n=argc>1?atoi(argv[1]):21;
    assert(1<=n&&n<=21);
    cout<<"k,N,unordered,distinct,loss,collisions,small_ratio_witnesses,max_multiplicity,max_small_odd_M,small_odd_pairs"<<endl;
    for(int k=1;k<=n;k++)check(k,argc>2);
}
