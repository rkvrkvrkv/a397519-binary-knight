// Exact projection and sign-chamber test for three ternary measurements.
// Run without arguments. All output goes to standard output.
// Compile with g++ -std=c++17 -O3 -ftrapv cones333.cpp -o cones333
// Signed arithmetic is integral. The -ftrapv option checks overflow.
// Encoding of a word is x+3*y+9*z. Label subsets use 3-bit masks.
// Zero encodes no contact. Other contacts are products of three nonempty
// proper subsets. The table dim3 has one index for each pair in a triple.
#include <bits/stdc++.h>
using namespace std;
constexpr int M=217;
unsigned char dim3[M][M][M];
int rank1[M],lev[M][3];
int enc(int x,int y,int z){return x?(x-1)*36+(y-1)*6+z:0;}
int permute(int c,int*p){int t=0;for(int i=0;i<3;i++)if(c>>i&1)t|=1<<p[i];return t;}
using tri=array<int,3>;

vector<pair<int,tri>> bases;
void assign(int d,tri a0,tri a1,tri a2){
    int s[]={0,1,2};
    do{
      array<tri,3> g{a0,a1,a2};
      int v[3];for(int i=0;i<3;i++)v[i]=enc(g[s[0]][i],g[s[1]][i],g[s[2]][i]);
      for(auto q:{tri{0,1,2},tri{0,2,1},tri{1,0,2},tri{1,2,0},tri{2,0,1},tri{2,1,0}})
           dim3[v[q[0]]][v[q[1]]][v[q[2]]]=d;
    }while(next_permutation(s,s+3));
}
vector<tri> variants(tri a){
 vector<tri>v;
 int p[]={0,1,2};do{tri g;for(int i=0;i<3;i++)g[i]=permute(a[i],p);v.push_back(g);}while(next_permutation(p,p+3));
 return v;
}
int bits(int a){return __builtin_popcount(unsigned(a));}
void load(){
 for(int x=1;x<=6;x++)for(int y=1;y<=6;y++)for(int z=1;z<=6;z++){
   int e=enc(x,y,z);lev[e][0]=x;lev[e][1]=y;lev[e][2]=z;
   rank1[e]=bits(x)+bits(y)+bits(z)-2;
 }
}
// Gluing rows are equations on n-1 affine pieces. The last piece is zero.
// Normalize by the gcd at each integer pivot. The check() method tests
// that no contrast is forced constant at any one measurement.
using I=long long;
constexpr int D=21;
using Eq=array<I,D>;
struct System{
 int last; Eq p[D]{};int rank=0;System(int n=4):last(n-1){}
 bool extend(Eq a,bool keep=true){
   for(int i=0;i<7*last;i++)if(a[i]){
    if(!p[i][i]){
      if(keep){p[i]=a;rank++;}return true;
    }
    I x=a[i],y=p[i][i],g=0;
    for(int j=i;j<7*last;j++){
      a[j]=a[j]*y-p[i][j]*x;
      g=gcd(g,a[j]);
    }
    if(g>1)for(int j=i;j<7*last;j++)a[j]/=g;
   }
   return false;
 }
 Eq row(int a,int b,int m){
   Eq u{};
   if(a<last)u[a*7+m]=1;
   if(b<last)u[b*7+m]=-1;
   return u;
 }
 void glue(int a,int b,int e){
   if(!e)return;
   Eq g=row(a,b,0);
   for(int j=0;j<3;j++){
       int cells=lev[e][j];int l=__builtin_ctz(cells);
       if(l){
          if(a<last)g[a*7+j*2+l]=1;
          if(b<last)g[b*7+j*2+l]=-1;
       }
       if(bits(cells)==2){
          int r=__builtin_ctz(cells&(cells-1));
          Eq h=row(a,b,j*2+r);
          if(l){
            if(a<last)h[a*7+j*2+l]=-1;
            if(b<last)h[b*7+j*2+l]=1;
          }
          extend(h);
       }
   }
   extend(g);
 }
 bool check(){
   for(int i=0;i<last;i++)for(int j=i+1;j<=last;j++)for(int k=0;k<3;k++)
     if(!extend(row(i,j,k*2+1),false)&&!extend(row(i,j,k*2+2),false))return false;
   return true;
 }
};



// Exact affine rank of a set of profiles.
bool spans(int mask){
 if(bits(mask)<7)return false;
 System s(2);
 for(int m=mask;m;m&=m-1){
    int t=__builtin_ctz(m);
    Eq row{};row[0]=1;
    for(int j=0;j<3;j++){
       if(t%3)row[2*j+t%3]=1;
       t/=3;
    }
    s.extend(row);
    if(s.rank==7)return true;
 }
 return false;
}
// Integer polyhedral feasibility of strict signs, with open-region branching.
using ll=long long;
const int width=9;
using V=array<ll,width>;
int dim;
ll dot(const V&a,const V&b){
 ll x=0;for(int j=0;j<dim;j++)x+=a[j]*b[j];return x;
}
void simplify(V&a){
 ll k=0;for(int i=0;i<dim;i++)k=gcd(k,a[i]);
 if(k>1)for(int i=0;i<dim;i++)a[i]/=k;
}
void turn(V&a){for(auto &w:a)w=-w;}
V meet(const V&a,const V&b,ll x,ll y){
 // a is positive with evaluation x, b has evaluation y.
 V z{};for(int i=0;i<dim;i++)z[i]=x*b[i]-y*a[i];simplify(z);return z;
}
// At most 6*27 comparison hyperplanes. Bitsets record active
// equalities on each extreme ray in the quotient by lineality.
using Active=bitset<162>;
struct Ray{V v;Active z;};
struct Cone {
 vector<V> lines;vector<Ray>rays;int k=0;
 void init(){
  for(int j=0;j<dim;j++){V v{};v[j]=1;lines.push_back(v);}
 }
 int test(const V&v)const{
  for(const auto&r:lines)if(dot(r,v))return 0;
  int t=0;for(const auto&r:rays){
    ll s=dot(r.v,v);int f=(s>0)-(s<0);
    if(f){if(t==-f)return 0;t=f;}
  }
  return t; // Only nonzero forms are queried.
 }
 bool impose(V v){
   if(k>=162)throw logic_error("too many active signs");
   // A line not killed by v gives the new ray directly.
   for(int j=0;j<(int)lines.size();j++){
     V p=lines[j];ll s=dot(v,p);if(!s)continue;
     if(s<0)s=-s,turn(p);
     lines.erase(lines.begin()+j);
     for(auto &q:lines)q=meet(p,q,s,dot(v,q));
     for(auto &q:rays)q.v=meet(p,q.v,s,dot(v,q.v)),q.z.set(k);
     Active old;for(int i=0;i<k;i++)old.set(i);
     rays.push_back({p,old});k++;return true;
   }
   vector<int>plus,minus;vector<Ray> next;
   vector<ll>h;
   for(int i=0;i<(int)rays.size();i++){
     ll x=dot(rays[i].v,v);h.push_back(x);
     if(x>=0)next.push_back(rays[i]);
     if(x>0)plus.push_back(i);
     if(x<0)minus.push_back(i);
     if(x==0)next.back().z.set(k);
   }
   if(plus.empty())return false;
   if(minus.empty())return true;
   // Adjacent opposite rays give precisely the new intersections.
   // The common face is two-dimensional iff it has no third ray.
   for(int i:plus)for(int j:minus){
      auto common=rays[i].z&rays[j].z;
      if(common.count()+lines.size()+2<(size_t)dim)continue;
      bool edge=true;
      for(int t=0;t<(int)rays.size();t++)if(t!=i&&t!=j&&(common&~rays[t].z).none()){edge=false;break;}
      if(edge){
        auto a=meet(rays[i].v,rays[j].v,h[i],h[j]);
        common.set(k);next.push_back({a,common});
      }
   }
   k++;rays.swap(next);return true;
 }
};

constexpr int maxN=4, Fmax=1+27*maxN*(maxN-1)/2;
struct Need{
 int mask;
 int a;
 int count;
};
using SignList=array<int,maxN+1>;
// For a word t to be available at answer a, all required strict
// inequalities against answers outside its tie class must hold.
// An impossible tie class gives req[a][t][0] = -1.
struct Region{
 int n;int E[maxN][maxN]{};
 SignList req[maxN][27]{};
 vector<Need> needs;
 vector<V> forms{{}};
 unordered_map<string,int> vars;
 int which(V v){
    int j=0;while(j<dim&&!v[j])j++;
    if(j==dim)return 0;
    int s=v[j]>0?1:-1;
    if(s<0)turn(v);simplify(v);
    string key((char*)v.data(),sizeof(ll)*dim);
    auto [it,b]=vars.emplace(key,forms.size());
    if(b)forms.push_back(v);
    return s*it->second;
 }
 void symbols(const vector<array<V,7>>&w,const vector<array<int,3>>&q){
    n=w.size();int e=0;
    V val[maxN][27]{};
    for(int a=0;a<n;a++){
       needs.push_back({(1<<27)-1,a,n==3?7:8});
       for(int t=0;t<27;t++){
         val[a][t]=w[a][0];
         for(int j=0;j<3;j++)if(int h=(t/(j==0?1:j==1?3:9))%3)
           for(int m=0;m<dim;m++)val[a][t][m]+=w[a][j*2+h][m];
       }
       for(int j=0;j<3;j++)for(int h=0;h<3;h++){
         int s=0;for(int t=0;t<27;t++)if((t/(j==0?1:j==1?3:9))%3==h)s|=1<<t;
         needs.push_back({s,a,1});
       }
       for(int b=a+1;b<n;b++){
          auto mask=q[e++];int P=0;
          for(int t=0;t<27;t++)if((mask[0]>>(t%3)&1)&&(mask[1]>>(t/3%3)&1)&&(mask[2]>>(t/9)&1))P|=1<<t;
          E[a][b]=E[b][a]=P;
          for(int j=0;j<3;j++)for(int h=0;h<3;h++)if(mask[j]>>h&1){
            int s=0;for(int t=0;t<27;t++)if((t/(j==0?1:j==1?3:9))%3==h)s|=1<<t;
            needs.push_back({s&P,a,1});
          }
       }
    }
    for(int t=0;t<27;t++)for(int a=0;a<n;a++){
      int m=0;bool ok=true;
      for(int b=0;b<n;b++)if(b!=a){
         if((E[a][b]>>t)&1){
           for(int c=0;c<n;c++)if(c!=a&&c!=b&&((E[a][c]^E[b][c])>>t&1))ok=false;
         }else{
           V d{};for(int j=0;j<dim;j++)d[j]=val[b][t][j]-val[a][t][j];
           int x=which(d);if(!x)ok=false;
           req[a][t][++m]=x;
         }
      }
      req[a][t][0]=ok?m:-1;
    }
 }

 int nodes=0;
 bool enough(int* masks)const{
    for(int j=0;j<n;j++)if(!spans(masks[j]))return false;
    return true;
 }
 // At an open node, avail is an upper bound on possible domains,
 // sure a lower bound. All tested requirements are monotone in them.
 bool check(const Cone&c){
    nodes++;
    int sign[Fmax];
    for(int j=1;j<(int)forms.size();j++)sign[j]=c.test(forms[j]);
    int avail[maxN]{},sure[maxN]{};
    int what[maxN][27]{};
    for(int a=0;a<n;a++)for(int t=0;t<27;t++){
       auto &v=req[a][t];if(v[0]<0)continue;
       bool ok=true;int first=0;
       for(int j=1;j<=v[0];j++){
           int h=v[j],g=sign[abs(h)]*h;
           if(g<0){ok=false;break;}
           if(!g)first=h;
       }
       if(ok){
          avail[a]|=1<<t;what[a][t]=first;
          if(!first)sure[a]|=1<<t;
       }
    }
    int score=100,choice=0;
    for(auto [s,a,k]:needs){
       int use=s&avail[a];int m=__builtin_popcount((unsigned)use)-k;
       if(m<0)return false;
       if(__builtin_popcount(unsigned(s&sure[a]))>=k)continue;
       if(m<score){
          choice=what[a][__builtin_ctz(use&~sure[a])];score=m;
       }
    }

    if(!enough(avail))return false;
    if(!choice){
       if(enough(sure)){
        return true;
       }
       for(int j=0;j<n&&!choice;j++)if(avail[j]!=sure[j])
          choice=what[j][__builtin_ctz(avail[j]^sure[j])];
       if(!choice)throw logic_error("no branch");
    }

    Cone a=c;V v=forms[abs(choice)];if(choice<0)turn(v);
    if(a.impose(v)&&check(a))return true;
    // If there was zero surplus then this sign was compulsory.
    if(!score)return false;
    Cone b=c;turn(v);return b.impose(v)&&check(b);
 }
};


vector<array<V,7>> kernel(System &s){
  if(7*s.last-s.rank>width)throw logic_error("nullspace too large");
  vector<array<V,7>>w(s.last+1);dim=0;
  for(int i=0;i<7*s.last;i++)if(!s.p[i][i]){
    Eq a{};a[i]=1;
    for(int t=i-1;t>=0;t--){
      auto &g=s.p[t];if(!g[t])continue;
      ll r=0;for(int k=t+1;k<7*s.last;k++)r-=g[k]*a[k];
      if(!r)continue;ll d=gcd(r,g[t]);
      for(int k=t+1;k<=i;k++)a[k]*=g[t]/d;
      a[t]=r/d;
    }
    for(int j=0;j<7*s.last;j++)w[j/7][j%7][dim]=a[j];
    dim++;
  }
  return w;
}

// First normalize a column by its label permutations. Sort the
// normalized columns, and minimize under the remaining edge permutations.
tri canonical(tri v){
 tri x=v;for(auto t:variants(v))x=min(x,t);return x;
}
vector<array<tri,3>> allTriangles(){
 vector<array<tri,3>> result;
 for(int n=0;n<=3;n++){
   vector<tri> axes;
   for(int a=0;a<=6;a++)for(int b=0;b<=6;b++)for(int c=0;c<=6;c++){
        tri v{a,b,c};
        if((a>0)!=(n>0)||(b>0)!=(n>1)||(c>0)!=(n>2))continue;
        if(v==canonical(v))axes.push_back(v);
   }
   for(auto x:axes)for(auto y:axes)if(x<=y)for(auto z:axes)if(y<=z){
      array<tri,3> A{x,y,z};bool valid=true;
      tri p{0,1,2};
      do{
        bool ok=true;for(int i=0;i<n;i++)if(p[i]>=n)ok=false;
        if(!ok)continue;
        auto B=A;for(auto&v:B)v=canonical({v[p[0]],v[p[1]],v[p[2]]});
        sort(B.begin(),B.end());if(B<A){valid=false;break;}
      }while(next_permutation(p.begin(),p.end()));
      if(valid)result.push_back(A);
   }
 }
 return result;
}
vector<tri> asBoxes(initializer_list<int> e){
  vector<tri> boxes;for(int x:e)boxes.push_back({lev[x][0],lev[x][1],lev[x][2]});
  return boxes;
}
void triangleTable(){
 int ct[15]{},accept[15]{};ll nodes=0;
 auto patterns=allTriangles();
 for(auto [a,b,c]:patterns){
   tri p;for(int i=0;i<3;i++)p[i]=enc(a[i],b[i],c[i]);
   auto [x,y,z]=p;
   System s(3);s.glue(0,1,x);s.glue(0,2,y);s.glue(1,2,z);
   int d=14-s.rank;ct[d]++;
   if(!s.check())continue;
   if(d<=9){
     Region r;r.symbols(kernel(s),asBoxes({x,y,z}));
     Cone c0;c0.init();bool ok=r.check(c0);nodes+=r.nodes;
     if(!ok)continue;
   }
   if(d<5)throw logic_error("triangle bound failed");
   if(d>9)continue; // A deficient four-set cannot use this pattern.
   if(d==5){
      cout<<"d5";for(auto axis:{a,b,c})for(int x:axis)cout<<" "<<x;
      cout<<endl;
   }
   accept[d]++;bases.push_back({d,p});
   for(auto i:variants(a))for(auto j:variants(b))for(auto k:variants(c))assign(d,i,j,k);
 }
 cout<<"triangle orbits "<<patterns.size()<<" nodes "<<nodes<<" CPU "<<clock()*1e-6<<endl;
 for(int d=0;d<=9;d++)if(ct[d])cout<<"d "<<d<<" tested "<<ct[d]<<" retained "<<accept[d]<<endl;
}

int main(){
 load();triangleTable();int goal=5;
 // A base triangle has minimum deficiency. Every independent
 // four-answer gluing row contributes to two of the four triangles.
 // Hence sum of deficiencies <= 14+2*goal and the minimum <= 6.
 I left=0,nodes=0;
 I byPivot[22]{},count[22]{},good[22]{},tested=0,active=0,total=0;
 for(auto [d,w]:bases){
   // 2*(21-goal) <= 4*(14-d)
   if(2*d>7+goal)continue;
   auto [A,B,C]=w;
   if(dim3[A][B][C]!=d)throw logic_error("base");
   System fixed;fixed.glue(0,1,A);fixed.glue(0,2,B);fixed.glue(1,2,C);
   if(fixed.rank!=14-d)throw logic_error("dimension");
   int limit=14+2*goal-d;
   for(int x=0;x<M;x++)for(int y=0;y<M;y++){
       int e=dim3[A][x][y];if(e<d||e+2*d>limit)continue;
       for(int z=0;z<M;z++){
           int f=dim3[B][x][z],h=dim3[C][y][z];
           if(f<d||h<d||e+f+h>limit)continue;
           if(rank1[x]+rank1[y]+rank1[z]<7+d-goal)continue;
           byPivot[d]++;tested++;
           auto q=fixed;
           q.glue(0,3,x);q.glue(1,3,y);q.glue(2,3,z);
           int g=21-q.rank;
           count[g]++;
           if(g>goal||!q.check())continue;
           active++;good[g]++;
           Region r;r.symbols(kernel(q),asBoxes({A,B,x,C,y,z})); 
           if(g!=dim)throw logic_error("kernel");
           Cone initial;initial.init();if(r.check(initial))left++;
           nodes+=r.nodes;
       }
   }
   total++;
 }
 cout<<"bases "<<total<<" tested "<<tested<<" valid "<<active<<" CPU "<<clock()*1e-6<<endl;
 cout<<"nodes "<<nodes<<" left "<<left<<endl;
 for(int d=0;d<22;d++)if(byPivot[d]||count[d])
   cout<<"d "<<d<<" base d "<<byPivot[d]<<" quad d "<<count[d]<<" sign tests "<<good[d]<<endl;
 if(left)return 1;
 cout<<"PASS"<<endl;
}
