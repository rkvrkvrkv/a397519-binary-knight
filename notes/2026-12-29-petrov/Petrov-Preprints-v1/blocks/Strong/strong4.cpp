#define ATOMS4_LIBRARY
#include "atoms4.cpp"
#include <numeric>
#include <random>
#include <utility>

// The input consists of rows of four balls, represented by colour counts.
namespace Strong {
using Bag=std::vector<int>;
constexpr int M=40;
std::vector<Vec> palette;
std::vector<Bag> tiny, reps, extras;
std::vector<std::array<int,35>> perms;
std::uint64_t total[40]={}, tested[40]={}, maxtries[40]={};
std::mt19937 rng(1773);
void require(bool ok){ if (!ok) throw std::runtime_error("invalid witness"); }

void atom(const Bag& raw){
    int n=int(raw.size());
    ++total[n];

    Bag base=raw;
    std::sort(base.begin(),base.end());
    if(n<=3){tiny.push_back(base);return;}
    Bag alt(n);
    for(auto &t:perms){
        for(int i=0;i<n;i++)alt[i]=t[base[i]];
        std::sort(alt.begin(),alt.end());
        if(alt<base)return;
    }
    reps.push_back(base);
}

// A witness lists the destination owner of every outgoing ball, in colour order.
int least(int m){int p=0; while(!(m&1)){m>>=1; ++p;} return p;}

struct Oracle {
  int n;
  int color[M][4]{}, dest[M][4]{};
  Mask neighbours[M]{};
  struct Group {int len=0, row[10]{}, pos[10]{};};
  Group G[4][4];
  Vec perm{};
  std::array<std::pair<int,int>,10> tasks;
  int cap;

  // Independent test of the actual destinations.
  void verify(const Bag& w) const{
    Mask out[M]{}, incoming[M]{};
    for(int i=0;i<n;i++){
      Vec cnt{};
      for(int p=0;p<4;p++){
        int j=dest[i][p], c=color[i][p];
        require(j>=0 && j<n && c>=0 && c<4);
        ++cnt[c];
        require(!(out[i]>>j&1) && !(incoming[j]>>c&1));
        out[i]|=Mask(1)<<j;
        incoming[j]|=Mask(1)<<c;
      }
      require(cnt==palette[w[i]]);
    }
    for(int i=0;i<n;i++){
      require(incoming[i]==15u);
      for(int j=0;j<n;j++)
          require((out[i]>>j&1)==(out[j]>>i&1));
    }
  }

  // Split a 4-regular bipartite graph into four perfect matchings.
  int idx[M]{}, link[M][4]{}, mate[M]{}, used[M]{};
  int allow[M]{}, labels[M][4]{};
  bool augment(int i,int stamp){
    int sub=allow[i];
    while(sub){
      int p=least(sub); sub&=sub-1;
      int j=link[i][p];
      if(used[j]==stamp)continue;
      used[j]=stamp;
      if(mate[j]<0 || augment(mate[j],stamp)){
          mate[j]=i; idx[i]=p; return true;
      }
    }
    return false;
  }
  void colour(int n0) {
    for(int i=0;i<n0;i++)allow[i]=15;
    for(int h=0;h<4;h++){
      std::fill(mate,mate+n0,-1);
      std::fill(used,used+n0,-1);
      for(int i=0;i<n0;i++)require(augment(i,i));
      for(int i=0;i<n0;i++){
        int p=idx[i]; labels[i][p]=h;allow[i]^=1<<p;
      }
    }
  }

  // A pair between classes a,b is selected recursively. A diagonal class may
  // have several loops, but at most one at each owner. Reverse duplicates are
  // excluded by the symmetric neighbour masks.
  bool match(int step,int left=-1,int right=-1) {
    if(step==10)return true;
    if(--cap<0)return false;
    auto [a,b]=tasks[step];
    bool diag=(a==b);
    Group &X=G[a][perm[b]],&Y=G[b][perm[a]];
    if(left<0)left=right=(1<<X.len)-1;
    if(!left)return match(step+1);
    int h=least(left), i=X.row[h]; left^=1<<h;
    int opt=diag?(left|(1<<h)):right;
    while(opt) {
      int k=least(opt); opt&=opt-1;
      int j=Y.row[k];
      if((neighbours[i]>>j&1) || (!diag&&i==j))continue;
      neighbours[i]|=Mask(1)<<j;neighbours[j]|=Mask(1)<<i;
      dest[i][X.pos[h]]=j;dest[j][Y.pos[k]]=i;
      if(match(step,diag?(left&~(1<<k)):left,right&~(1<<k)))return true;
      neighbours[i]&=~(Mask(1)<<j);neighbours[j]&=~(Mask(1)<<i);
      if(cap<0)return false;
    }
    return false;
  }
  // Input sets of 4 through 6 owners always symmetrize after a column permutation.
  bool small(){
    // Use a simple distribution of labels by a colour-wise matching search.
    std::vector<int> P(n); std::iota(P.begin(),P.end(),0);
    // Enumerate a permutation for each colour by a direct, bounded assignment.
    int avail[M]{}, need[M]{};
    for(int j=0;j<n;j++)avail[j]=15;
    auto search=[&](auto&&self,int t)->bool{
      if(t==4*n)return true;
      int i=t/4,p=t%4,c=color[i][p];
      for(int j=0;j<n;j++){
        if((need[i]>>j&1)||!(avail[j]>>c&1))continue;
        need[i]|=1<<j; avail[j]^=1<<c; dest[i][p]=j;
        if(self(self,t+1))return true;
        need[i]^=1<<j; avail[j]^=1<<c;
      }
      return false;
    };
    require(search(search,0));
    do{
       bool ok=true;
       for(int i=0;i<n;i++)for(int j=0;j<i;j++)
           ok&=((need[i]>>P[j]&1)==(need[j]>>P[i]&1));
       if(ok){
         int inv[8]{};
         for(int i=0;i<n;i++)inv[P[i]]=i;
         for(int i=0;i<n;i++)for(int p=0;p<4;p++)dest[i][p]=inv[dest[i][p]];
         return true;
       }
    }while(std::next_permutation(P.begin(),P.end()));
    return false;
  }
  void solve(const Bag& w){
    n=int(w.size()); require(4<=n&&n<=39);
    ++tested[n];
    int by[4][M]{},num[4]{};
    for(int i=0;i<n;i++){
      int p=0;
      for(int c=0;c<4;c++)for(int k=0;k<palette[w[i]][c];k++){
        color[i][p]=c;
        by[c][num[c]++]=4*i+p++;
      }
      require(p==4);
    }
    for(int c=0;c<4;c++)require(num[c]==n);
    if(n<=6){require(small());verify(w);return;}
    int s=(n+3)/4;
    for(int it=1;it<=500;it++){
      for(int c=0;c<4;c++){
        for(int k=n-1;k>0;k--)std::swap(by[c][k],by[c][rng()%(k+1)]);
        for(int k=0;k<4*s;k++){
          int z=(k<n?by[c][k]:4*n+(4*s-n)*c+k-n);
          link[z/4][z%4]=s*c+k/4;
        }
      }
      colour(4*s);
      for(auto &line:G)for(auto &g:line)g.len=0;
      for(int i=0;i<n;i++)for(int p=0;p<4;p++){
        auto &g=G[color[i][p]][labels[i][p]];
        require(g.len<10);
        g.row[g.len]=i;g.pos[g.len]=p;g.len++;
      }
      perm={0,1,2,3};
      do{
        int u=0;
        bool ok=true;
        for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){
          if(G[a][perm[b]].len!=G[b][perm[a]].len)ok=false;
          tasks[u++]={a,b};
        }
        if(!ok)continue;
        for(int a=0;a<4;a++)tasks[u++]={a,a};
        cap=120;
        std::fill(neighbours,neighbours+n,0u);
        if(match(0)){
           verify(w);
           maxtries[n]=std::max(maxtries[n],std::uint64_t(it));
           return;
        }
      }while(std::next_permutation(perm.begin(),perm.end()));
    }
    std::cerr<<"FAILED "<<n<<" ";
    for(auto z:w){for(int x:palette[z])std::cerr<<x;std::cerr<<" ";}std::cerr<<"\n";
    throw std::runtime_error("unresolved profile");
  }
};

void extend(int from,Bag bag){
   extras.push_back(bag);
   for(int i=from;i<(int)tiny.size();i++)if(tiny[i].size()+bag.size()<=3){
     Bag bigger=bag;bigger.insert(bigger.end(),tiny[i].begin(),tiny[i].end());
     extend(i,bigger);
   }
}
Bag join(Bag a,const Bag& b){a.insert(a.end(),b.begin(),b.end());return a;}
int run(){
  for(int a=0;a<=4;a++)for(int b=0;b<=4-a;b++)for(int c=0;c<=4-a-b;c++)
     palette.push_back({a,b,c,4-a-b-c});
  Vec p={0,1,2,3};
  do{
    std::array<int,35> table{};
    for(int i=0;i<35;i++){
      Vec t{};for(int j=0;j<4;j++)t[j]=palette[i][p[j]];
      table[i]=int(std::find(palette.begin(),palette.end(),t)-palette.begin());
    }
    perms.push_back(table);
  }while(std::next_permutation(p.begin(),p.end()));
  Proof proof;proof.emit=atom;proof.run("1111",36,256524,false);
  extend(0,{});
  std::cout<<"representatives "<<reps.size()<<" tiny "<<tiny.size()<<" extra "<<extras.size()<<"\n";
  require(reps.size()==10867 && tiny.size()==70 && extras.size()==82);
  for(int i=1;i<=39;i++)require(total[i]==proof.hist[i]);
  Oracle oracle;
  for(auto &a:tiny)for(auto &b:extras)if(a.size()+b.size()>=4)
    for(auto &c:extras)oracle.solve(join(join(a,b),c));
  for(auto &a:reps)for(auto &b:extras)
    oracle.solve(join(a,b));
  std::uint64_t cnt=0;
  for(int n=4;n<=39;n++) {
    std::cout<<n<<" checked="<<tested[n]<<" max_tries="<<maxtries[n]<<"\n";cnt+=tested[n];
  }
  require(cnt==1354394);
  std::cout<<"PASS witnesses "<<cnt<<"\n";
  return 0;
}
}
int main(){return Strong::run();}

