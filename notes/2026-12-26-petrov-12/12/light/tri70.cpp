// h=7 with twelve small owners. The output lists every exceptional matrix
// encountered and one triple for it. No external search package is used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

using Row = array<int,7>;
constexpr int N = 1716; // C(13,6)
using Bits = bitset<N>;

vector<Row> rows;
int pair_index[N][N];
vector<Bits> bad;
Bits over[7][8],first[64],suffix[N];
Row remaining;
int chosen[12];
uint64_t nodes[13],exceptions;
int min_count=221;

void generate(int i=0,int s=7,Row z={}){
    if(i==6){z[6]=s;rows.push_back(z);return;}
    for(int j=s;j>=0;j--){z[i]=j;generate(i+1,s-j,z);}
}

// Column loads p >= q >= r of three rows are the three largest entries of w.
bool universal(Row w){
    int p=0,q=0,r=0;
    for(int a:w){
        if(a>p)swap(a,p);
        if(a>q)swap(a,q);
        r=max(r,a);
    }
    return p<=7 && p+q<=12 && p+q+r<=17;
}

void prepare(){
    generate();
    if(rows.size()!=N)abort();
    remaining.fill(12);
    for(int i=0;i<N;i++){
        int viol=0;
        for(int j=0;j<6;j++)if(rows[i][j]<rows[i][j+1])viol|=1<<j;
        for(int m=0;m<64;m++)if(!(m&viol))first[m].set(i);
        for(int j=0;j<7;j++)for(int k=0;k<rows[i][j];k++)over[j][k].set(i);
    }
    for(int i=N-1;i>=0;i--){
        if(i+1<N)suffix[i]=suffix[i+1];
        suffix[i].set(i);
    }
    map<Row,int> index;
    for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
        Row r;
        for(int c=0;c<7;c++)r[c]=rows[i][c]+rows[j][c];
        auto [it,ins]=index.emplace(r,int(bad.size()));
        pair_index[i][j]=pair_index[j][i]=it->second;
        if(!ins)continue;
        Bits b;
        for(int k=0;k<N;k++){
            Row w;
            for(int c=0;c<7;c++)w[c]=r[c]+rows[k][c];
            if(!universal(w))b.set(k);
        }
        bad.push_back(b);
    }
}

bool hall(int W){
    for(int C=1;C<128;C++){
        int supply=0;
        for(int i=0;i<12;i++)if(!(W>>i&1)){
            int a=0;
            for(int c=0;c<7;c++)if(C>>c&1)a+=rows[chosen[i]][c];
            supply+=min(a,5);
        }
        if(supply<5*__builtin_popcount(C))return false;
    }
    return true;
}

bool check_exception(){
    int witness=0,count=0;
    for(int W=1;W<4096;W++)if(__builtin_popcount(W)==3&&hall(W)){
        witness=W;count++;
    }
    min_count=min(min_count,count);
    exceptions++;
    for(int p:chosen){
        for(int a:rows[p])cout<<a;
        cout<<" ";
    }
    cout<<witness<<" "<<count<<"\n";
    return count>0;
}

// Every row in a counterexample extending this prefix must be in opts.
// The adjacent column prefixes coded by eq are equal.
bool search(int h,Bits opts,int eq){
    nodes[h]++;
    if(h==12)return check_exception();
    for(int c=0;c<7;c++)if(remaining[c]<7)opts&=~over[c][remaining[c]];
    for(int c=0;c<7;c++)if(remaining[c]>0){
        int need=(remaining[c]-1)/(12-h);
        if(need>=7||(opts&over[c][need]).none())return true;
    }
    Bits valid=opts&first[eq];
    for(int p=valid._Find_first();p<N;p=valid._Find_next(p)){
        auto &z=rows[p];
        if(z[0]*(12-h)<remaining[0])break;
        int next_eq=eq;
        for(int c=0;c<6;c++)if(z[c]!=z[c+1])next_eq&=~(1<<c);
        Bits next=opts&suffix[p];
        for(int t=0;t<h;t++)next&=bad[pair_index[p][chosen[t]]];
        for(int c=0;c<7;c++)remaining[c]-=z[c];
        chosen[h]=p;
        if(!search(h+1,next,next_eq))return false;
        for(int c=0;c<7;c++)remaining[c]+=z[c];
    }
    return true;
}
int main(){
    prepare();
    Bits all;all.set();
    bool ok=search(0,all,63);
    cerr<<(ok?"OK":"COUNTEREXAMPLE")<<" exceptions "<<exceptions
        <<" minimum_count_on_exceptions "<<min_count<<"\n";
    cerr<<"nodes";
    for(auto h:nodes)cerr<<" "<<h;
    cerr<<"\n";
    return ok?0:1;
}
