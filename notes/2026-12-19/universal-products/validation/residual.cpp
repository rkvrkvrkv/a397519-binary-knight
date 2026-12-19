// Exact full-table decomposition for digits 2 and 3 in base four.
// Build with g++ -O3 -std=c++17 residual.cpp -o residual
// Uses unsigned integers throughout. Large products are compared in 128 bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for the certificate
#endif
using namespace std;
using Z=uint64_t;
using Wide=__uint128_t;
using Row=array<Z,4>;
using Ratio=pair<Z,Z>;
struct Hit{ Z p,q,h; };
static Ratio ratio(Z x,Z y) { Z g=gcd(x,y); return {x/g,y/g}; }

static set<Row> direct(const vector<Z>& w){
    map<Wide,vector<pair<Z,Z>>> seen;
    set<Row> out;
    for(Z x:w)for(Z y:w)if(y<=x){
        auto &v=seen[Wide(x)*y];
        for(auto [a,b]:v) {
            Row z{x,y,a,b}; sort(z.rbegin(),z.rend()); out.insert(z);
        }
        v.emplace_back(x,y);
    }
    return out;
}

void count(int k,const vector<int>& primes) {
    const Z L=Z(1)<<k;
    vector<Z> words{0};
    for(int i=0;i<k;i++){
        vector<Z> v;
        for(Z a:words){v.push_back(4*a+2); v.push_back(4*a+3);}
        words.swap(v);
    }
    // X < L^2. Keep the odd divisors 1 < p < L of every word X.
    // Two solutions at the same reduced ratio require odd p and q.
    vector<Z> columns;
    columns.reserve(8*L);
    vector<Z> D;
    for(Z x:words){
        Z a=x; if(a%2==0)a/=2;
        D.clear(); D.push_back(1);
        for(Z r:primes){
            if(r*r>a)break;
            if(a%r)continue;
            size_t end=D.size();
            for(Z u=1;a%r==0;){
                a/=r; u*=r;
                if(u<L)for(size_t i=0;i<end;i++)
                    if(D[i]*u<L)D.push_back(D[i]*u);
            }
        }
        if(a>1 && a<L){
            size_t end=D.size();
            for(size_t i=0;i<end;i++)if(D[i]*a<L)D.push_back(D[i]*a);
        }
        for(Z p:D)if(p>1)columns.push_back(((x/p)<<k)|p);
    }
    sort(columns.begin(),columns.end());
    vector<Hit> hits;
    for(size_t i=0,j;i<columns.size();i=j){
        Z a=columns[i]>>k;
        for(j=i;j<columns.size()&&(columns[j]>>k)==a;j++){
            Z p=columns[j]&(L-1);
            for(size_t m=i;m<j;m++){
                Z q=columns[m]&(L-1);
                if(gcd(p,q)==1) hits.push_back({p,q,a});
            }
        }
    }
    vector<Z>().swap(columns);
    sort(hits.begin(),hits.end(),[](const Hit& a,const Hit& b){
        return a.p!=b.p ? a.p<b.p : a.q<b.q;
    });
    set<Row> rows;
    for(size_t i=0,j;i<hits.size();i=j){
        Z p=hits[i].p,q=hits[i].q;
        for(j=i;j<hits.size()&&hits[j].p==p&&hits[j].q==q;j++)
            for(size_t m=i;m<j;m++){
                Z a=hits[m].h,c=hits[j].h;
                Row v{p*a,q*a,p*c,q*c};
                sort(v.rbegin(),v.rend());
                assert(v[0]>v[1] && v[2]>v[3] && Wide(v[0])*v[3]==Wide(v[1])*v[2]);
                rows.insert(v);
            }
    }
    if(k<=10)assert(direct(words)==rows);
    if(k<=15){
        const int known[]={0,0,0,0,0,0,0,1,3,4,19,21,58,68,239,273};
        assert(rows.size()==size_t(known[k]));
    }
    set<Ratio> family;
    for(int s=1;3*s<=k;s++){
        Z t=Z(1)<<(2*s);
        family.insert({t*t*t-t+1,t*t*t-t*t+1});
    }
    Z single=0,all=0,bounded=0,rest=0;
    for(auto v:rows){
        auto a=ratio(v[0],v[1]), b=ratio(v[0],v[2]);
        single+=a==Ratio{61,49} || b==Ratio{61,49};
        if(family.count(a)||family.count(b))all++;
        else if(min(a.first,b.first)<=4096)bounded++;
        else rest++;
    }
    assert(all+bounded+rest==rows.size());
    cout<<k<<','<<rows.size()<<','<<single<<','<<all<<','<<bounded<<','<<rest<<endl;
}

int main(int argc,char** argv){
    int stop=argc>1?atoi(argv[1]):19;
    assert(1<=stop&&stop<=20);
    const int L=1<<stop;
    vector<bool> composite(L);
    vector<int> primes;
    for(int p=3;p<L;p+=2)if(!composite[p]){
        primes.push_back(p);
        if(int64_t(p)*p<L)for(int j=p*p;j<L;j+=2*p)composite[j]=true;
    }
    cout<<"k,C,slice61,D,other_small,E"<<endl;
    for(int k=1;k<=stop;k++)count(k,primes);
}
