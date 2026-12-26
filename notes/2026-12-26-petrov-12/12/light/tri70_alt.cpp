// Exhaustive check of h=7, H=0. Standard C++20.
// Rows are ordered by increasing sum of squares, then lexicographically.
// At leaves test the owner-side cuts of Proof.md (1) directly.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <utility>
#include <cassert>
using namespace std;
using Row=array<int,7>;
constexpr int N=1716,S=38760,W=(N+63)/64;
using U=uint64_t;
struct Types{
    array<U,W> word{};
    void add(int i){word[i>>6]|=U(1)<<(i&63);}
    void intersect(const Types& b){for(int i=0;i<W;i++) word[i]&=b.word[i];}
    void unite(const Types& b){for(int i=0;i<W;i++) word[i]|=b.word[i];}
    bool all_in(const Types& b)const{
        for(int i=0;i<W;i++)if(word[i]&~b.word[i])return false;
        return true;
    }
};
int norm(const Row& r){int v=0; for(int a:r)v+=a*a;return v;}
// Stars and bars in seven bins.
vector<Row> bins(int n){
    vector<Row> a;
    for(unsigned f=0;f<1U<<(n+6);f++)if(popcount(f)==6){
        Row v{};
        int j=0;
        for(int i=0;i<n+6;i++){
            if(f>>i&1)j++;else v[j]++;
        }
        a.push_back(v);
    }
    return a;
}
vector<Row> rows;
Types all,suffix[N],order_ok[64],forbidden[S],within[7][7],over[128][7];
uint16_t key[N][N];
int choose[21][7],chosen[12];
U nodes[13],leaves;
int least=221;
void prepare(){
    rows=bins(7);assert(rows.size()==N);
    sort(rows.begin(),rows.end(),[](const Row& a,const Row& b){
        return norm(a)!=norm(b)?norm(a)<norm(b):a>b;
    });
    for(int j=0;j<N;j++){
        all.add(j);
        for(int i=0;i<=j;i++)suffix[i].add(j);
        for(int b=0;b<64;b++){
            bool sorted=true;
            for(int c=0;c<6;c++)if((b>>c&1)&&rows[j][c]<rows[j][c+1])sorted=false;
            if(sorted)order_ok[b].add(j);
        }
        for(int c=0;c<7;c++)for(int x=rows[j][c];x<7;x++)within[c][x].add(j);
        for(unsigned mask=1;mask<128;mask++)if(popcount(mask)<=3){
            int value=0;
            for(int c=0;c<7;c++)if(mask>>c&1)value+=rows[j][c];
            for(int x=0;x<value;x++)over[mask][x].add(j);
        }
    }
    for(int k=0;k<=20;k++){
        choose[k][0]=1;
        for(int j=1;j<=min(6,k);j++)choose[k][j]=choose[k-1][j]+choose[k-1][j-1];
    }
    auto rank=[](const Row& r){
        int p=0,idx=0;
        for(int j=0;j<6;j++){
            p+=r[j];idx+=choose[p++][j+1];
        }
        return idx;
    };
    vector<Row> sums=bins(14);
    assert(sums.size()==S);
    // Generated bar masks increase in colex order.
    for(int t=0;t<S;t++){
        assert(rank(sums[t])==t);
        for(unsigned mask=1;mask<128;mask++)if(popcount(mask)<=3){
            int cap=5*popcount(mask)+2;
            for(int c=0;c<7;c++)if(mask>>c&1)cap-=sums[t][c];
            if(cap<0){forbidden[t]=all;break;}
            if(cap<7)forbidden[t].unite(over[mask][cap]);
        }
    }
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        Row q{};
        for(int c=0;c<7;c++)q[c]=rows[i][c]+rows[j][c];
        int k=rank(q);
        assert(k>=0&&k<S&&sums[k]==q);
        key[i][j]=k;
    }
}
void finish(){
    leaves++;
    for(int id:chosen)if(*max_element(rows[id].begin(),rows[id].end())<6){
        cerr<<"An exceptional row has maximum below six"<<endl;
        exit(3);
    }
    // Submodular cut (1), all 4096 sets of owners. Only sets of size at
    // most five may rule out a triple, but no size reduction is needed here.
    array<Row,4096> values{};
    vector<pair<unsigned,int>> barriers;
    for(unsigned mask=1;mask<4096;mask++){
        int p=countr_zero(mask);
        int f=-2*popcount(mask);
        for(int c=0;c<7;c++){
            auto& v=values[mask][c];
            v=values[mask&(mask-1)][c]+rows[chosen[p]][c];
            f+=min(7,v);
        }
        if(f<15)barriers.push_back({mask,f});
    }
    int count=0;
    for(unsigned t=1;t<4096;t++)if(popcount(t)==3){
        bool accepted=true;
        for(auto [x,f]:barriers)if(5*popcount(x&t)>f){accepted=false;break;}
        count+=accepted;
    }
    if(count<1){cerr<<"Counterexample"<<endl;exit(2);}
    least=min(least,count);
    for(int i=11;i>=0;i--){for(int d:rows[chosen[i]])cout<<d;cout<<' ';}
    cout<<count<<'\n';
}
void search(const Row& rest,int n,int tied,Types usable){
    nodes[n]++;
    if(!n){assert(rest==Row{});finish();return;}
    for(int c=0;c<7;c++){
        int s=rest[c];
        if(s>7*n)return;
        if(s<7)usable.intersect(within[c][s]);
    }
    for(int c=0;c<7;c++)if(rest[c]&&usable.all_in(within[c][(rest[c]-1)/n]))return;
    for(int w=0;w<W;w++){
        for(U available=usable.word[w]&order_ok[tied].word[w];available;available&=available-1){
            int j=64*w+countr_zero(available);
            Row next=rest;
            int still=tied;
            for(int c=0;c<7;c++){
                next[c]-=rows[j][c];
                if(c>0&&rows[j][c]!=rows[j][c-1])still&=~(1<<(c-1));
            }
            Types permitted=usable;
            permitted.intersect(suffix[j]);
            for(int i=n;i<12;i++)permitted.intersect(forbidden[key[chosen[i]][j]]);
            chosen[n-1]=j;
            search(next,n-1,still,permitted);
        }
    }
}
int main(){
    prepare();
    Row r{};r.fill(12);
    search(r,12,63,all);
    U total=0;
    for(int i=12;i>=0;i--){cerr<<nodes[i]<<(i?", ":"\n");total+=nodes[i];}
    assert(leaves==57&&least==80);
    cerr<<"PASS nodes="<<total<<" exceptions="<<leaves<<" minimum_count="<<least<<'\n';
    return 0;
}
