// Standalone C++17 exhaustive search. Prefix generation, comparison and
// symmetry testing follow decode.cpp. All stripe arguments are in Double.md
// and Stripes.md. This program handles n=12, d=5 or 6. The default task is 2<=r=t<=d-2.
#include <ctime>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using mask_t = unsigned;
constexpr int MAX_N=12, MAX_D=6;
using Mat = array<mask_t,MAX_N>;
using Grps = array<mask_t,MAX_N>;
int n,d;
mask_t all;
static inline int pop(mask_t v){ return __builtin_popcount(v); }
static inline int first(mask_t v){ return __builtin_ctz(v); } // precondition v != 0
static inline mask_t bit(int i){return 1u<<i;}
static inline mask_t low(mask_t v){return v & -v;}
void demand(bool yes,const string& what){if(!yes) throw runtime_error(what);}
uint64_t complete=0, canonical=0, sym_count=0, seen_moves=0, seen_perms=0;
array<uint64_t,MAX_N+1> prefixes{};

// Compare to a fixed target using the stabilizer of its previous rows.
// Group j consists of columns with a common bit prefix in the target.
// For a trial next row its largest image has the ones first in every group.
// Thus agreement of prefix lengths can be checked by comparing counts.
struct Target {
    struct Step {
        int count, upto;
        int want[MAX_N];
    } step[MAX_N];
    int k;
    Target(const Mat& rows,int k):k(k){
        Grps cells;
        cells[0]=all;
        int size=1;
        for(int z=0;z<k;++z){
            auto& at=step[z];
            at.count=size;
            Grps next;
            int m=0;
            at.upto=0;
            for(int j=0;j<size;++j){
                mask_t ones=cells[j]&rows[z], zeros=cells[j]^ones;
                if(ones&&zeros&&low(ones)<zeros)
                    throw runtime_error("target columns out of lexicographic order");
                at.want[j]=pop(ones);
                if(ones)at.upto=j+1;
                if(ones)next[m++]=ones;
                if(zeros)next[m++]=zeros;
            }
            size=m;
            copy_n(next.begin(),m,cells.begin());
        }
    }

    bool dfs(const Mat& a, mask_t rem, const Grps& cells, int z) const {
        auto& at=step[z];
        mask_t tie=0;
        mask_t prev=0;
        for(mask_t r=rem;r;r&=r-1){
            auto x=a[first(r)];
            if(x==prev) continue; // interchangeable identical rows
            prev=x;
            int j=0;
            for(;j<at.upto;++j){
                int delta=pop(x&cells[j])-at.want[j];
                if(delta>0)return true;
                if(delta<0)break;
            }
            if(j==at.upto)tie|=low(r);
        }
        if(z+1==k)return false;
        while(tie){
            mask_t pick=low(tie);
            tie^=pick;
            auto x=a[first(pick)];
            Grps next;
            int m=0;
            for(int j=0;j<at.count;++j){
                mask_t ones=cells[j]&x, zeros=cells[j]^ones;
                if(ones)next[m++]=ones;
                if(zeros)next[m++]=zeros;
            }
            if(dfs(a,rem^pick,next,z+1))return true;
        }
        return false;
    }

    bool larger(const Mat& a) const {
        Grps init;
        init[0]=all;
        return dfs(a,bit(k)-1,init,0);
    }
};

// A symmetric column-to-row relabelling preserves the pairwise intersection
// sizes, in addition to the required cross-bit identities. Search over all
// bijections compatible with these two necessary constraints.
struct Symmetry {
    const Mat& a;
    Mat col{};
    mask_t row_inter[MAX_N][MAX_D+1]{};
    int col_inter[MAX_N][MAX_N];
    explicit Symmetry(const Mat& a):a(a){}
    bool solve(mask_t todo, const Mat& choices) const {
        if(!todo)return true;
        int i=-1, best=MAX_N+1;
        for(mask_t u=todo;u;u&=u-1){
            int j=first(u), count=pop(choices[j]);
            if(!count)return false;
            if(count<best){best=count; i=j;}
        }
        auto rest=todo^bit(i);
        for(mask_t rr=choices[i];rr;rr&=rr-1){
            int r=first(rr);
            Mat fresh;
            mask_t u=rest;
            for(;u;u&=u-1){
                int j=first(u);
                mask_t legal=(a[r]&bit(j))?col[i]:(all^col[i]);
                fresh[j]=choices[j]&legal&~bit(r)&row_inter[r][col_inter[i][j]];
                if(!fresh[j])break;
            }
            if(!u && solve(rest,fresh))return true;
        }
        return false;
    }
    bool check(){
        for(int i=0;i<n;++i)
            for(mask_t b=a[i];b;b&=b-1)col[first(b)]|=bit(i);
        uint64_t rc[MAX_N]{}, cc[MAX_N]{};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int x=pop(a[i]&a[j]), y=pop(col[i]&col[j]);
            row_inter[i][x]|=bit(j);
            col_inter[i][j]=y;
            rc[i]+=uint64_t(1)<<(5*x);
            cc[i]+=uint64_t(1)<<(5*y);
        }
        Mat choices{};
        for(int i=0;i<n;++i){
            for(int j=0;j<n;++j)if(cc[i]==rc[j])choices[i]|=bit(j);
            if(!choices[i])return false;
        }
        return solve(all, choices);
    }
};

// Prefix test. For a fixed column pair, every row 01 must have a distinct
// earlier partner 10. A proposed injection is ruled out if a subset of its
// pairs improves the prefix, or solves the full instance. Cache by flipped
// row mask, independent of which pairing led to that subset.
struct PrefixPair {
    const Mat& a;
    const Target& goal;
    mask_t pair;
    int k;
    mask_t X=0,Y=0;
    int8_t cache[1<<(2*MAX_D)]{};
    mask_t indices[2*MAX_D];
    mask_t smallX=0,smallY=0;
    PrefixPair(const Mat& a,const Target& g,mask_t i, mask_t j):a(a),goal(g),pair(i|j),k(g.k){
        int m=0;
        for(int z=0;z<k;++z){
            auto x=a[z]&pair;
            if(x==i){smallX|=bit(m);indices[m++]=bit(z);X|=bit(z);}
            if(x==j){smallY|=bit(m);indices[m++]=bit(z);Y|=bit(z);}
        }
    }
    bool improved(mask_t pattern){
        if(pattern==(smallX|smallY))return false; // entire columns interchanged
        auto& known=cache[pattern];
        if(!known){
            Mat b=a;
            for(auto r=pattern;r;r&=r-1)b[first(indices[first(r)])]^=pair;
            known=(goal.larger(b) || (k==n && Symmetry(b).check()))?1:-1;
        }
        return known==1;
    }
    bool extend(mask_t left, mask_t right, mask_t* subsets,int count){
        if(!right)return true;
        if(count>=(1<<MAX_D))throw runtime_error("prefix width exceeds bound");
        auto y=low(right);
        for(auto xx=left&(y-1);xx;xx&=xx-1){
            auto x=low(xx);
            int i=0;
            for(;i<count;++i){
                auto pattern=subsets[i]|x|y;
                if(improved(pattern))break;
                subsets[i+count]=pattern;
            }
            if(i==count&&extend(left^x,right^y,subsets,2*count))return true;
        }
        return false;
    }
    bool survives(){
        if(!Y)return true;
        mask_t subsets[1<<MAX_D];
        subsets[0]=0;
        return extend(smallX,smallY,subsets,1);
    }
};

vector<mask_t> masks;
uint64_t pre[10]{},static_ok[10]{},survive[10]{};
bool reference=false,remaining=false;
uint64_t branch[7][7]{};
int chosen_r=0;
ofstream dump;

// A stripe option marks precisely those (a,b) for which a
// row is paired to one of the first r equal rows.
// Equality case t=r. Each row's forbidden cells are r parallel lines.
// Per (a,b) at most r such marks and at most X earlier unmarked 01s.
// Use low 36 bits for cells, planes for carry-less updates.
struct Stripes{
 using W=uint64_t;
 struct Stage{
   W options[40];int no=0;
   W minimum[6]{};
 };
 Stage s[12];
 int k,r;
 bool transfer=false;
 const Mat& row;
 W chosen[12]{};
 W stripe_for_label[12]{};
 static W cells(){return (1ULL<<(d*(n-d)))-1;}
 bool perfect_rec(mask_t* choices,int p,int m,mask_t used){
    if(p==m)return true;
    for(auto j=choices[p]&~used;j;j&=j-1)
      if(perfect_rec(choices,p+1,m,used|low(j)))return true;
    return false;
 }
 struct List {int sz=0;W vals[40];};
 struct Moves {List l[12];int z=0;};
 List find_stripes(mask_t bits,W fixed,int i){
    List out{};
    if(bits==row[i]){
       for(int j=0;j<s[i].no;j++)if(!((s[i].options[j]^chosen[i])&fixed))
          out.vals[out.sz++]=s[i].options[j];
       return out;
    }
    mask_t a=row[0]&~bits,b=bits&~row[0];int u=pop(a);
    if(u<r)return out;
    W rect=0;
    for(mask_t x=a;x;x&=x-1)rect|=(W)b<<((n-1-first(x))*(n-d));
    if(u==r){
       if(!((rect^chosen[i])&fixed))out.vals[out.sz++]=rect;
       return out;
    }
    for(mask_t q:{a,b}){
      for(mask_t g=q;g;g=(g-1)&q)if(pop(g)==r){
         W pat=0;for(auto e=g;e;e&=e-1)pat|=stripe_for_label[first(e)];
         pat&=rect;if(!((pat^chosen[i])&fixed))out.vals[out.sz++]=pat;
      }
    }
    return out;
 }
 bool fit(const Moves& m,int t,const W*cnt){
    if(t==m.z)return true;
    for(int j=0;j<m.l[t].sz;j++){
       W v=m.l[t].vals[j];
       if(v&cnt[r-1])continue;
       W fresh[6];fresh[0]=cnt[0]|v;
       for(int u=1;u<r;u++)fresh[u]=cnt[u]|(cnt[u-1]&v);
       if(fit(m,t+1,fresh))return true;
    }
    return false;
 }
 // After changing two columns, all other pairs can keep
 // their old markings. Enumerate every legal stripe for every
 // row under those exact agreements. No ordering condition here.
 bool can_move(mask_t pair,int x,int y){
    W fixed=cells()&~(stripe_for_label[first(pair)]|stripe_for_label[first(pair&(pair-1))]);
    Moves m;W cnt[6]{};
    for(int i=r;i<n;i++){
       auto p=find_stripes(row[i]^((i==x||i==y)?pair:0),fixed,i);
       if(!p.sz)return false;
       if(p.sz==1){
          W v=p.vals[0];
          if(v&cnt[r-1])return false;
          for(int u=r-1;u>0;u--)cnt[u]|=cnt[u-1]&v;
          cnt[0]|=v;
       } else m.l[m.z++]=p;
    }
    return fit(m,0,cnt);
 }
 // Require a matching for every original pair, injecting the
 // unmarked 01 rows into earlier 10 rows. For each edge in the
 // matching check the above condition after the edge alone.
 bool transport(){
    mask_t dom[6];
    for(int i=n-1;i>0;i--)for(int j=i-1;j>=0;j--){
       mask_t pair=bit(i)|bit(j),left=0;
       W ab=stripe_for_label[i]&stripe_for_label[j];
       int m=0;
       for(int y=r;y<n;y++){
          mask_t v=row[y]&pair;
          if(v==bit(i))left|=bit(y);
          if(v!=bit(j)||(chosen[y]&ab))continue;
          mask_t c=0;
          for(auto l=left;l;l&=l-1)if(can_move(pair,first(l),y))c|=low(l);
          if(!c)return false;
          dom[m++]=c;
       }
       if(!perfect_rec(dom,0,m,0))return false;
    }
    return true;
 }

 int wa[6],mb[7],M=0;
 // Necessary conditions on how many marks yet-unseen rows can add.
 bool future(const W*cnt){
   int total=0;
   for(int b=0;b<n-d;b++){
      int m=mb[b],z[6],Z=0;
      if(!m)continue;
      for(int a=0;a<d;a++){
         int e=0;
         while(e<r&&(cnt[e]&(1ULL<<(a*(n-d)+b))))++e;
         z[a]=r-e;
         Z+=z[a];
      }
      if(m==1){
         if(Z==0||Z==r)continue;
         if(Z<r)return false;
         for(int a=0;a<d;a++)if(!z[a]&&!wa[a])return false;
         total+=d-Z;
         continue;
      }
      int best=1000;
      for(int v=0;v<=m && best>0;v++)for(int c=0;c<=m-v;c++){
         int X=r*c+d*v-Z;
         if(X<0||X>=best||X>M||X>v*(d-r-1))continue;
         int lo=0,hi=0;bool bad=false;
         for(int a=0;a<d;a++){
            int t=z[a]-v;
            if(t>c||t+wa[a]<0){bad=true;break;}
            lo+=max(0,t);hi+=min(c,t+wa[a]);
         }
         if(!bad&&lo<=r*c&&hi>=r*c)best=X;
      }
      if(best==1000)return false;
      total+=best;
   }
   return total<=r*M;
 }
 Stripes(const Mat& a,int len,int reps):k(len),r(reps),row(a){
    for(int p=0;p<d;p++)for(int q=0;q<n-d;q++){
       W z=1ULL<<(p*(n-d)+q);
       stripe_for_label[n-1-p]|=z; stripe_for_label[q]|=z;
    }
    for(int p=0;p<d;p++){
        wa[p]=d;for(int i=0;i<k;i++)wa[p]-=bool(a[i]&bit(n-1-p));
        M+=wa[p];
    }
    for(int p=0;p<n-d;p++){
        mb[p]=d;for(int i=0;i<k;i++)mb[p]-=bool(a[i]&bit(p));
    }
    int bal[36]{};
    for(int i=r;i<k;i++){
       auto& z=s[i]; W edges=0,line[2][8]{};
       for(int p=0;p<d;p++)for(int q=0;q<n-d;q++){
          bool x=a[i]&bit(n-1-p),y=a[i]&bit(q);
          int u=p*(n-d)+q;
          W h=1ULL<<u;
          if(!x&&y){line[0][p]|=h;line[1][q]|=h;edges|=h;}
          bal[u]+=y-x;
          if(bal[u]>0) z.minimum[bal[u]-1]|=h;
       }
       if(pop(a[i]&~a[0])==r)z.options[z.no++]=edges;
       else for(int side:{0,1}){
           W v[6];int j=0;
           for(int u=0;u<(side?n-d:d);u++)if(line[side][u])v[j++]=line[side][u];
           for(mask_t m=1;m<bit(j);m++)if(pop(m)==r){
              W mask=0;for(auto h=m;h;h&=h-1)mask|=v[first(h)];z.options[z.no++]=mask;
           }
       }
    }
 }
 // cnt[j] is the set of cells already marked at least j+1 times.
 // A cell may never be marked more than r times. A pair cannot have
 // more unmarked 01 rows than earlier 10 rows outside the first r.
 bool dfs(int i,const W* cnt){
    if(i==k)return k==n?(!transfer||transport()):future(cnt);
    auto& z=s[i];
    W must=0;
    for(int j=0;j<r;j++){
      W x=z.minimum[j]&~cnt[j];
      if(j>0&&(x&~cnt[j-1]))return false;
      must|=x;
    }
    if(must&cnt[r-1])return false;
    for(int j=0;j<z.no;j++){
       W o=z.options[j];
       if((must&~o)||(o&cnt[r-1]))continue;
       W fresh[6]; fresh[0]=cnt[0]|o;
       for(int u=1;u<r;u++)fresh[u]=cnt[u]|(cnt[u-1]&o);
       chosen[i]=o;if(dfs(i+1,fresh))return true;
    }
    return false;
 }
 bool good(bool test_transfer=false){ transfer=test_transfer; W c[6]{};return dfs(r,c); }
};
bool strips(const Mat& a,int len){
   int r=1;while(r<len&&a[r]==a[0])r++;
   if(r==len||r==d)return true;
   int t=pop(a[r]&~a[0]);
   if(t>r)return false;
   if(t<r)return true;
   if(r==d-1)return true; // not a branch searched here
   return Stripes(a,len,r).good();
}

void generate(Mat& root, int k, const Mat& heights){
    ++prefixes[k];
    if(k==n)return;
    mask_t full=0, forced=0, ties=0;
    for(int j=0;j<n;++j){
        if(int(heights[j])==d)full|=bit(j);
        if(int(heights[j])==d-(n-k))forced|=bit(j);
        if(j+1<n&&heights[j]==heights[j+1])ties|=bit(j);
    }
    for(mask_t x:masks){
        if((k&&x>root[k-1]) || (x&full) || ((x&forced)!=forced)
            || (x&~(x>>1)&ties))continue;
        if(k==1&&x!=root[0])continue;
        if(k==d-(remaining?1:2)&&x==root[0])continue;
        if(k>=2&&root[k-1]==root[0]&&x!=root[0]){
            int t=pop(x&~root[0]);
            if(remaining ? t>=k : t!=k)continue;
            if(chosen_r&&chosen_r!=k)continue;
        }
        root[k]=x;
        int len=k+1;
        Target goal(root,len);
        if(len==n)++complete; 
        if(!reference && len<n && !strips(root,len))continue;
        if(goal.larger(root))continue;
        if(n==2*d){
            Mat w{};
            for(int i=0;i<len;i++)w[i]=all^root[i];
            if(goal.larger(w))continue;
        }
        if(len==n){
            ++canonical;
            if(Symmetry(root).check()){++sym_count;continue;}
        }
        bool ok=true;
        for(int i=n-1;i>=1&&ok;--i)for(int j=i-1;j>=0;--j){
            if(!PrefixPair(root,goal,bit(i),bit(j)).survives()){ok=false;break;}
        }
        if(!ok)continue;
        if(len==n){
           int z=1;while(z<n&&root[z]==root[0])z++;
           pre[z]++;
           if(remaining){
               ++branch[z][pop(root[z]&~root[0])];
               if(dump.is_open()){
                  for(int i=0;i<n;i++)dump<<root[i]<<(i+1==n?'\n':' ');
               }
           }
           if(!reference){
               Stripes candidate(root,len,z);
               if(!candidate.good(false))continue;
               ++static_ok[z];
               if(dump.is_open()){
                  for(int i=0;i<n;i++)dump<<root[i]<<(i+1==n?'\n':' ');
               }
               if(!candidate.good(true))continue;
               ++survive[z];
               cerr<<"UNRESOLVED";
               for(int i=0;i<n;i++)cerr<<' '<<root[i];
               cerr<<'\n';
           }
        }
        Mat updated=heights;
        for(auto r=x;r;r&=r-1)++updated[first(r)];
        generate(root,len,updated);
    }
    root[k]=0;
}


int main(int argc,char**argv){
    if(argc<2||argc>5){
        cerr<<"Usage: stripes 5|6 [r, 0 for all] [test|baseline|remaining] [dump_file]\n";
        return 2;
    }
    n=12;
    d=stoi(argv[1]);
    if(d!=5&&d!=6)return 2;
    if(argc>=3)chosen_r=stoi(argv[2]);

    if(argc>=4){
       if(string(argv[3])=="baseline")reference=true;
       else if(string(argv[3])=="remaining")reference=remaining=true;
       else if(string(argv[3])!="test")return 2;
    }
    if(chosen_r&&(chosen_r<2||chosen_r>d-(remaining?1:2)))return 2;
    if(argc==5){
       dump.open(argv[4]);
       if(!dump||(reference&&!remaining))return 2;
    }
    all=bit(n)-1;
    for(mask_t a=1;a<=all;a++)if(pop(a)==d)masks.push_back(a);
    Mat root{};
    generate(root,0,{});
    if(dump.is_open()){dump.close();if(!dump)return 2;}
    cout<<"n="<<n<<" d="<<d<<" prefixes";
    for(int j=0;j<=n;j++)cout<<" "<<prefixes[j];
    cout<<" full="<<complete<<" canonical="<<canonical<<" symmetric="<<sym_count<<"\n";
    for(int j=2;j<=d-(remaining?1:2);j++)if(!chosen_r||chosen_r==j){
       cout<<"r="<<j<<" roots="<<pre[j];
       if(remaining)for(int t=1;t<j;t++)cout<<" t"<<t<<"="<<branch[j][t];
       if(!reference)cout<<" static="<<static_ok[j]<<" survive="<<survive[j];
       cout<<"\n";
    }
    cout<<"CPU="<<double(clock())/CLOCKS_PER_SEC<<"\n";
    if(!reference){
       cout<<(prefixes[n]?"UNRESOLVED":"PASS")<<endl;
       return prefixes[n]?1:0;
    }
    return 0;
}
