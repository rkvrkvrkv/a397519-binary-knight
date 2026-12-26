// Independent verification of Check I in Proof.md, for l = 9,10,11.
// No input files. Build with g++ -std=c++20 -O3 -march=native paired_alt.cpp.
// The proof uses heavy subsets B of active columns, not clipped capacities.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int W=8, TYPES=3432, FULL=1<<W;
using Vec=array<int,W>;
using Set=bitset<TYPES>;
using U=uint64_t;
struct Type {
    Vec row{};
    array<uint8_t,FULL> sum{};
};
struct Test {
    int B; // set of active columns
    int cap; // sum of the D entries, minus the required threshold
    int extra; // 0,1,2 additional rows to discard
};
int L,m,W0; // L = number of rows; m = active columns; W0 includes hidden mass
vector<Type> types;
Set at_most[FULL][8],universe,neighbors[TYPES];
Vec full_D,initial;
int sum_D,omega;
vector<Test> tests;
U visits,problems,done;
int prefix[11];
int pc(int x){return popcount(unsigned(x));}

// Append a hidden column so that every row has weight exactly seven.
void lines(int j,int mass,Vec& r){
    if(j+1<W0){
        for(int x=0;x<=mass;x++){r[j]=x;lines(j+1,mass-x,r);}
    }else{
        r[j]=mass;
        int id=types.size();
        assert(id<TYPES);
        universe.set(id);
        types.push_back(Type{r});
        Type& t=types.back();
        for(int B=0;B<1<<W0;B++){
            int q=0;
            for(int c=0;c<W0;c++)if(B>>c&1)q+=r[c];
            t.sum[B]=q;
            for(int val=q;val<=7;val++)at_most[B][val].set(id);
        }
    }
}
void init_types(){
    types.clear();universe.reset();
    for(auto& zone:at_most)for(auto& s:zone)s.reset();
    Vec r{};lines(0,7,r);
}
int subset_sum(const Vec& v,int B){
    int total=0;
    for(int i=0;i<W0;i++)if(B>>i&1)total+=v[i];
    return total;
}
void make_tests(){
    tests.clear();
    // If X has size h and d=L-2-h remaining rows, then a failure
    // needs at least 5|B|+2d+11 units left in B. The totals in B
    // and in those rows are at most 12|B| and 7d, respectively.
    for(int h=0;h<=L-9;h++){
        int d=L-2-h;
        for(int B=1;B<1<<m;B++){
            int y=5*pc(B)+2*d+11;
            int mass=subset_sum(initial,B);
            if(y<=7*d&&y<=mass)tests.push_back({B,mass-y,h});
        }
    }
}
Set possible_partners(int id){
    // Necessary conditions for a pair of rows to be useless.
    // Allow any possible witness before looking at the other rows.
    Set out;
    const auto& t=types[id];
    for(int i=0;i<m;i++){
        out|=~at_most[1<<i][7-t.row[i]];
        for(int j=i+1;j<W0;j++){
            if(L>9&&initial[i]+initial[j]<20)continue;
            if(L>9&&j>=m)continue;
            int B=(1<<i)|(1<<j),q=t.sum[B];
            if(q>=6)out|=~at_most[B][12-q];
        }
    }
    for(auto [B,limit,h]:tests){
        int cap=limit-t.sum[B];
        if(cap>=0)out|=at_most[B][min(cap,7)];
    }
    return out&universe;
}
struct Rule{
    int i,j;
    int high_columns=0,high_need=0;
    // All nonstatic tests have |B|=4 or 5 and cap <=3 after subtracting Y.
    struct Demand{int B,cap,h;};
    vector<Demand> extra;
};
Rule pairs[55];
bool prepare(int i,int j){
    auto& a=types[prefix[i]];auto& b=types[prefix[j]];
    auto& rule=pairs[i*(i-1)/2+j];
    rule.i=i;rule.j=j;rule.high_columns=0;rule.extra.clear();
    for(int c=0;c<m;c++)if(a.row[c]+b.row[c]>7)return false;
    for(int c=0;c<m;c++)for(int d=c+1;d<W0;d++){
        int B=(1<<c)|(1<<d);
        int y=a.sum[B]+b.sum[B];
        if(y<13)continue;
        // At L=9 even one active + the hidden aggregate counts as a bad pair.
        if(L==9)return false;
        if(d>=m||initial[c]+initial[d]<20)continue;
        assert(rule.high_columns==0&&y<=14);
        rule.high_columns=B;rule.high_need=20-y;
    }
    // Already defective without deleting extra rows?
    int excess=0;
    for(int c=0;c<m;c++)excess+=max(0,full_D[c]-a.row[c]-b.row[c]);
    if(excess>=omega)return false;
    for(auto [B,limit,h]:tests)if(h){
        int cap=limit-a.sum[B]-b.sum[B];
        if(cap>=0){
            assert(cap<2*h);
            rule.extra.push_back({B,cap,h});
        }
    }
    return true;
}

// Returns true if the pair already has a witness in the prefix.
// Otherwise collects a necessary disjunction on at least one future row.
bool witness(const Rule& r,int depth,Set& out){
    if(r.high_columns){
        int B=r.high_columns;
        for(int k=0;k<depth;k++)
            if(k!=r.i&&k!=r.j&&types[prefix[k]].sum[B]>=r.high_need)return true;
        if(depth<L)out|=~at_most[B][r.high_need-1];
    }
    for(auto [B,cap,h]:r.extra){
        int first=100,second=100;
        for(int k=0;k<depth;k++)if(k!=r.i&&k!=r.j){
            int x=types[prefix[k]].sum[B];
            if(x<first){second=first;first=x;}
            else second=min(second,x);
        }
        if(h==1){
            if(first<=cap)return true;
            if(depth<L)out|=at_most[B][cap];
        }else{
            if(first+second<=cap)return true;
            if(depth<L&&first<=cap)out|=at_most[B][cap-first];
            if(depth+2<=L)out|=at_most[B][cap/2];
        }
    }
    return false;
}
// This literal independent final test implements (9) and the compatibility
// definition directly. Reaching this routine at all disproves the search.
[[noreturn]] void full_counterexample(){
    for(int i=0;i<L;i++)for(int j=0;j<i;j++){
        Vec y{};
        for(int c=0;c<W0;c++)y[c]=types[prefix[i]].row[c]+types[prefix[j]].row[c];
        bool compatible=(*max_element(y.begin(),y.begin()+m)<=7);
        if(L==9){
            for(int c=0;c<m;c++)for(int d=c+1;d<W0;d++)
                if(y[c]+y[d]>12)compatible=false;
        }else for(int k=0;k<L;k++)if(k!=i&&k!=j)
            for(int c=0;c<m;c++)for(int d=c+1;d<m;d++)
                if(y[c]+y[d]+types[prefix[k]].row[c]+types[prefix[k]].row[d]>=20)
                    compatible=false;
        if(!compatible)continue;
        int least=100;
        for(int S=1;S<1<<L;S++)if((S>>i&1)&&(S>>j&1)){
            int q=25+2*L-sum_D-2*pc(S);
            for(int c=0;c<m;c++){
                int val=0;
                for(int k=0;k<L;k++)if(S>>k&1)val+=types[prefix[k]].row[c];
                q+=min(val,full_D[c]);
            }
            least=min(least,q);
        }
        assert(least<15);
    }
    cerr<<"Counterexample at "<<L<<" "<<m<<endl;
    for(int k=0;k<L;k++){
        for(int c=0;c<W0;c++)cerr<<types[prefix[k]].row[c];
        cerr<<endl;
    }
    exit(2);
}

void search(int depth,const Vec& remaining,Set allowed,U pending){
    ++visits;
    int count=L-depth;
    size_t best=TYPES+1;
    Set choices;
    auto require=[&](const Set& necessary){
        Set can=necessary&allowed;
        size_t size=can.count();
        if(size<best){best=size;choices=can;}
        return size!=0;
    };
    // At a complete table only the pair tests remain.
    if(count){
        for(int c=0;c<W0;c++){
            int x=remaining[c];
            if(x<0||x>7*count)return;
            if(x<7)allowed&=at_most[1<<c][x];
            if(x>7*(count-1))allowed&=~at_most[1<<c][x-7*(count-1)-1];
        }
        if(allowed.none())return;
        for(int c=0;c<W0;c++)if(remaining[c])
            if(!require(~at_most[1<<c][(remaining[c]-1)/count]))return;
    }
    int i=depth-1;
    for(int j=0;j<i;j++)if(prepare(i,j))pending|=U(1)<<(i*(i-1)/2+j);
    for(U p=pending;p;p&=p-1){
        int t=countr_zero(p);
        Set extra;
        if(witness(pairs[t],depth,extra))pending&=~(U(1)<<t);
        else if(!count||!require(extra))return;
    }
    if(!count){
        assert(remaining==Vec{});
        full_counterexample();
    }
    assert(best>0&&best<=types.size());
    // Classify multisets by the smallest present element of 'choices'.
    for(size_t id=0;id<types.size();id++)if(choices.test(id)){
        Vec next=remaining;
        for(int c=0;c<W0;c++)next[c]-=types[id].row[c];
        prefix[depth]=id;
        search(depth+1,next,allowed&neighbors[id],pending);
        allowed.reset(id);
    }
}
void solve_one(){
    sum_D=accumulate(full_D.begin(),full_D.begin()+m,0);
    int r=25+2*L-sum_D;
    if(r>10||r<(L==9?8:5))return;
    int hidden=7*L-5*m-sum_D;
    if(hidden<0)return;
    if(L==11&&(m!=8||r!=10||count(full_D.begin(),full_D.begin()+m,1)>1))return;
    initial.fill(0);
    for(int c=0;c<m;c++)initial[c]=5+full_D[c];
    if(W0>m)initial[m]=hidden;
    assert(accumulate(initial.begin(),initial.end(),0)==7*L);
    problems++;
    omega=7+2*L;
    make_tests();
    for(int id=0;id<int(types.size());id++)neighbors[id]=possible_partners(id);
    U before=visits;
    search(0,initial,universe,0);
    done++;
    cout<<L<<" "<<m<<" ";
    for(int c=m-1;c>=0;c--)cout<<full_D[c];
    cout<<" "<<visits-before<<'\n';
}
void profiles(int c,int least){
    if(c==m){solve_one();return;}
    for(int x=least;x<=7;x++){full_D[c]=x;profiles(c+1,x);}
}
int main(){
    U total=0;
    for(L=9;L<=11;L++){
        for(m=1;m<=(L==11?8:7);m++){
            W0=m+(L!=11);
            init_types();
            visits=problems=done=0;
            profiles(0,1);
            assert(problems==done);
            total+=done;
            if(problems)cout<<"PASS l="<<L<<" m="<<m<<" profiles="<<problems<<" visits="<<visits<<endl;
        }
    }
    if(total!=239)return 3;
    return 0;
}
