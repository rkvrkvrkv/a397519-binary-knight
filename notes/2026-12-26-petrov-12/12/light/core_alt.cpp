/*
   Independent finite check for L=8..10, 4<=m<=L-3, all D in [1,7].
   Compile with g++ -O3 -std=c++20 core_alt.cpp -o core_alt (no NDEBUG).
   Instead of an inequality on slack, we tabulate all possible splits
   of the remaining row mass between a column subset and its complement.
*/
#include <array>
#include <algorithm>
#include <bit>
#include <bitset>
#include <cassert>
#include <iostream>
#include <numeric>
#include <functional>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;
constexpr int LMAX=10, MMAX=7, MULT=1<<MMAX, ALL=3432, MASS=LMAX*7;
using Row=array<int,MMAX>;
using Bag=bitset<ALL>;
using U=unsigned long long;
struct Bound {
    // upper loss unrestricted, after preventing zero, after preventing one
    int free=-100, nozero=-100, noone=-100;
};
Bound bounds[LMAX+1][MASS+1][MASS+1];
void fill_bounds(){
    bounds[0][0][0]={0,0,0};
    for(int k=1;k<=LMAX;k++)for(int x=0;x<=7*k;x++)for(int y=0;y<=7*k-x;y++){
        auto& next=bounds[k][x][y];
        for(int p=0;p<=min(7,x);p++)for(int q=max(0,3-p);q<=min(7-p,y);q++){
            auto prev=bounds[k-1][x-p][y-q];
            int value=max(0,2-p);
            next.free=max(next.free,prev.free+value);
            if(p)next.nozero=max(next.nozero,prev.nozero+value);
            if(p!=1)next.noone=max(next.noone,prev.noone+value);
        }
    }
}

struct RowType{
    Row v;
    int sum=0;
    array<signed char,MULT> step{};  // q_i(C)-2
};
int L,m,M,rank_target;
Row initial;
vector<RowType> rows;
Bag at_least[MMAX][9], weight_at_least[9], zero_cut[MULT], one_cut[MULT], evader[MULT][8];
void add_type(Row& v,int j,int sum){
    if(j<m){
        for(int x=0;x+sum<=7;x++){v[j]=x;add_type(v,j+1,sum+x);}
        return;
    }
    if(sum<3)return;
    const int id=rows.size();
    assert(id<ALL);
    rows.push_back(RowType{v,sum});
    auto &r=rows.back();
    for(int x=0;x<=sum;x++)weight_at_least[x][id]=true;
    for(int i=0;i<m;i++)for(int x=0;x<=v[i];x++)at_least[i][x][id]=true;
    for(int c=0;c<M;c++){
        int q=0;
        for(int i=0;i<m;i++)if(c>>i&1)q+=v[i];
        r.step[c]=q-2;
        if(!q)zero_cut[c][id]=1;
        if(q==1)one_cut[c][id]=1;
        if(popcount(unsigned(c))==2&&q>=6)
            for(int need=6;need<=q;need++)evader[c][need][id]=1;
    }
}
U visits=0,cases=0;
int chosen[LMAX];
struct Cut { int c,base; };
vector<Cut> rootcuts;
struct Potential {
    int c, score, floor;
    Bound bound;
};
void literal_check(){
    int nsub=1<<L;
    vector<int> val(nsub);
    for(int t=1;t<nsub;t++){
        int u=-2*popcount(unsigned(t));
        for(int c=0;c<m;c++){
            int a=0;
            for(int i=0;i<L;i++)if(t>>i&1)a+=rows[chosen[i]].v[c];
            u+=min(a,initial[c]-5);
        }
        assert(u>0);
        val[t]=u;
    }
    auto delta=[&](int sub){
        int best=100;
        for(int t=1;t<nsub;t++)if((t&sub)==sub)best=min(best,val[t]);
        return best;
    };
    for(int i=0;i<L;i++){
        assert(delta(1<<i)<15-rank_target);
        for(int j=0;j<i;j++){
            Row total{};
            for(int a=0;a<m;a++)total[a]=rows[chosen[i]].v[a]+rows[chosen[j]].v[a];
            bool compatible=*max_element(total.begin(),total.end())<=7;
            if(L==10){
                for(int l=0;l<L;l++)if(l!=i&&l!=j)
                    for(int a=0;a<m;a++)for(int b=0;b<a;b++)
                    if(total[a]+total[b]+rows[chosen[l]].v[a]+rows[chosen[l]].v[b]>=20)
                        compatible=false;
            }else{
                sort(total.begin(),total.end(),greater<int>());
                compatible &= total[0]+total[1]<=12;
                compatible &= accumulate(total.begin()+1,total.end(),0)>=2;
            }
            if(compatible)assert(delta((1<<i)|(1<<j))<5);
        }
    }
    cout<<"counterexample dimensions "<<L<<' '<<m<<" r "<<rank_target<<endl;
    for(int i=0;i<L;i++){
        for(int j=0;j<m;j++)cout<<rows[chosen[i]].v[j]<<' ';
        cout<<endl;
    }
    exit(2);
}

void search(const int depth,const Row& left,const int mass,Bag alive){
    visits++;
    int k=L-depth;
    assert(3*k<=mass&&mass<=7*k);
    Bag pivot;
    size_t npick=ALL+1;
    auto require=[&](const Bag& eligible){
        const auto size=eligible.count();
        if(size<npick){npick=size;pivot=eligible;}
        return size!=0;
    };
    if(k){
        const int lo=max(3,mass-7*(k-1));
        alive &= weight_at_least[lo];
        int hi=min(7,mass-3*(k-1));
        alive &= ~weight_at_least[hi+1];
        for(int c=0;c<m;c++)if(left[c]<7)alive &=~at_least[c][left[c]+1];
        if(!require(alive & weight_at_least[(mass+k-1)/k]))return;
        for(int c=0;c<m;c++)if(left[c]){
            int target=(left[c]+k-1)/k;
            if(target>7||!require(alive & at_least[c][target]))return;
        }
    }
    Potential pending[MULT]; int count=0;
    for(auto cut:rootcuts){
        int c=cut.c,score=cut.base;
        for(int i=0;i<depth;i++)score+=min(0,int(rows[chosen[i]].step[c]));
        if(c!=M-1&&score<=0)return;
        int x=0;
        for(int j=0;j<m;j++)if(c>>j&1)x+=left[j];
        const Bound& z=bounds[k][x][mass-x];
        int lower=max((c==M-1?0:1),score-z.free);
        if(lower<=4)pending[count++]={c,score,lower,z};
    }
    for(int i=0;i<depth;i++)for(int j=i;j<depth;j++){
        auto& a=rows[chosen[i]];
        auto& b=rows[chosen[j]];
        Bag alternatives;
        if(i!=j){
            int peak=0,subtotal=0;
            bool unrestricted=false;
            for(int x=0;x<m;x++){
                int cell=a.v[x]+b.v[x];
                peak=max(peak,cell); subtotal+=cell;
                if(peak>7){unrestricted=true;break;}
                for(int y=0;y<x;y++){
                    int pair=cell+a.v[y]+b.v[y];
                    if(pair<=12)continue;
                    if(L<10){unrestricted=true;break;}
                    int need=20-pair; assert(need==6||need==7);
                    for(int r=0;r<depth;r++)if(r!=i&&r!=j){
                        auto& extra=rows[chosen[r]].v;
                        if(extra[x]+extra[y]>=need){unrestricted=true;break;}
                    }
                    if(k&&left[x]+left[y]>=need)alternatives|=evader[(1<<x)|(1<<y)][need];
                }
                if(unrestricted)break;
            }
            if(unrestricted||(L<10&&subtotal-peak<2))continue;
        }
        bool done=false;
        for(int e=0;e<count;e++){
            auto& z=pending[e];
            int excess=max(0,int(a.step[z.c]));
            if(i!=j)excess+=max(0,int(b.step[z.c]));
            int threshold=(i==j?14-rank_target:4)-excess;
            if(threshold<z.floor)continue;
            int missing=z.score-threshold;
            if(missing<=0){done=true;break;}
            // A witness still needs missing units of loss on this cut.
            if(missing>z.bound.nozero)alternatives|=zero_cut[z.c];
            else if(missing>z.bound.noone)alternatives|=one_cut[z.c];
            else {alternatives|=zero_cut[z.c]; alternatives|=one_cut[z.c];}
        }
        if(done)continue;
        if(!k||!require(alive & alternatives))return;
    }
    if(!k)literal_check();
    for(size_t z=pivot._Find_first();z<rows.size();z=pivot._Find_next(z)){
        Row next=left;
        auto& r=rows[z];
        for(int j=0;j<m;j++)next[j]-=r.v[j];
        chosen[depth]=z;
        search(depth+1,next,mass-r.sum,alive);
        alive[z]=false;
    }
}
void profile(int j,int last){
    if(j<m){
        for(int x=6;x<=last;x++){initial[j]=x;profile(j+1,x);}
        return;
    }
    int mass=accumulate(initial.begin(),initial.end(),0);
    rank_target=25+2*L-(mass-5*m);
    if(rank_target<11||rank_target>12||mass>7*L||mass<3*L)return;
    rootcuts.clear();
    Bag alive=weight_at_least[3];
    for(int c=0;c<M;c++){
        int x=0,u=0;
        for(int i=0;i<m;i++)if(c>>i&1)x+=initial[i];else u+=initial[i]-5;
        if(u-bounds[L][x][mass-x].free<=4)rootcuts.push_back({c,u});
    }
    // A row that already fails a necessary cut bound in the root
    // cannot occur at any later depth. This uses the same DP after
    // reserving its mass, independently of the order of row choices.
    for(size_t id=0;id<rows.size();id++){
        auto& row=rows[id];
        bool possible=false;
        for(auto cut:rootcuts) {
            int c=cut.c, left=cut.base+min(0,int(row.step[c]));
            if(c!=M-1&&left<=0){possible=false;break;}
            if(possible)continue;
            int x=-2-row.step[c];
            for(int j=0;j<m;j++)if(c>>j&1)x+=initial[j];
            int y=mass-row.sum-x;
            if(x<0||y<0)continue;
            int score=max(c==M-1?0:1,left-bounds[L-1][x][y].free);
            if(score+max(0,int(row.step[c]))<=14-rank_target)possible=true;
        }
        if(!possible)alive[id]=0;
    }
    cases++;
    search(0,initial,mass,alive);
}
int main(int argc,char**argv){
    assert(argc==3);
    L=atoi(argv[1]);m=atoi(argv[2]);
    assert(L>=8&&L<=10&&m>=4&&m<=L-3);
    M=1<<m;
    fill_bounds();
    Row r{};
    add_type(r,0,0);
    profile(0,12);
    cout<<"L="<<L<<" m="<<m<<" profiles="<<cases<<" visits="<<visits<<" failures=0"<<endl;
}
