// Construct actual exchanges. Compile with c++ -std=c++17 -O3 swaps.cpp -o swaps.
// Read n k and any number of consecutive lists of n*k colour labels (zero-based,
// owner-major order, k balls per owner, n of each colour).
#define main certificate_main
#include "petrov.cpp"
#undef main
#include <queue>
using Vec=vector<int>;
using Tab=vector<Vec>;
int k;
vector<pair<int,int>> action;
void loadStrategy(){
 if(d<=2)return;
 string file="cert/"+to_string(n)+"."+to_string(d)+".txt";
 ifstream f(file);if(!f)throw runtime_error("no table for this dimension");
 string s;int a,b;
 while(f>>s>>a>>b){
  M p=read6(s);Profile h=profile(p);int id=rep.size();
  int prev=first.count(h.key)?first.at(h.key):-1;
  linkto.push_back(prev);first[h.key]=id;rep.push_back(p);sigs.push_back(h);action.emplace_back(a,b);
 }
}
// Properly n-edge-colour the row clones versus original colours. For an
// uncoloured edge, interchange two auxiliary labels along a Kempe chain.
Tab equitable(const Vec& hue){
 int copies=(k+n-1)/n,L=n*copies;
 Tab slots(L+k,Vec(n,-1));Vec owner(n*k);
 for(int e=0;e<n*k;e++){
  int x=owner[e]=(e/k)*copies+(e%k)/n,y=L+hue[e];
  int a=0,b=0;while(slots[x][a]>=0)++a;while(slots[y][b]>=0)++b;
  int p=x,c=b;
  while(true){
   int g=slots[p][c];swap(slots[p][a],slots[p][b]);
   if(g<0)break;
   p=owner[g]==p?L+hue[g]:owner[g];c=a+b-c;
  }
  if(slots[x][b]>=0||slots[y][b]>=0)throw runtime_error("Kempe chain");
  slots[x][b]=slots[y][b]=e;
 }
 return Tab(slots.begin()+L,slots.end());
}
M exceptions(const Tab& z){
 Tab a(n,Vec(n));M m{};
 for(const Vec &r:z)for(int j=0;j<n;j++)a[j][r[j]/k]++;
 for(int j=0;j<n;j++){
  for(int x=0;x<n;x++){
   if(a[j][x]<k/n||a[j][x]>(k+n-1)/n)throw runtime_error("unbalanced");
   if(a[j][x]!=(k+n/2)/n)m[j]|=1u<<x;
  }
  if(wt(m[j])!=d)throw runtime_error("wrong exception count");
 }
 return m;
}
// Each original colour contributes an arc from the owner of its a-ball
// to the owner of its b-ball. Extract disjoint paths from excess to deficit.
vector<Vec> paths(const Tab& z,int a,int b){
 Vec bal(n),used(k);Tab edges(n);
 for(int y=0;y<k;y++){
  int x=z[y][a]/k,t=z[y][b]/k;
  bal[x]++;bal[t]--;edges[x].push_back(y);
 }
 vector<Vec> result;
 for(int u=0;u<n;u++)if(bal[u]==1){
  Vec from(n,-1);queue<int> Q;Q.push(u);from[u]=k;int sink=-1;
  while(!Q.empty()&&sink<0){
   int x=Q.front();Q.pop();
   for(int y:edges[x])if(!used[y]){
    int v=z[y][b]/k;if(from[v]>=0)continue;
    from[v]=y;if(bal[v]<0){sink=v;break;}Q.push(v);
   }
  }
  if(sink<0)throw runtime_error("no deficit");
  --bal[u];++bal[sink];Vec P;
  while(sink!=u){
   int y=from[sink];used[y]=1;P.push_back(y);sink=z[y][a]/k;
  }
  result.push_back(P);
 }
 return result;
}
void solve(const Vec& hues){
 if(n<=0||k<=0)throw runtime_error("dimensions");
 Vec freq(k);
 for(int y:hues){if(y<0||y>=k)throw runtime_error("hue");freq[y]++;}
 for(int c:freq)if(c!=n)throw runtime_error("bad column total");
 Tab z=equitable(hues);int steps=0;M cand{};cand.fill(allmask);
 for(;;){
  M m=exceptions(z);
  if(symmetric(m,allmask,cand))break;
  int id=lookup(m);
  if(id<0||action[id].first<0)throw runtime_error("missing strategy");
  int a=-1,b=-1;
  for(int i=0;i<n;i++){
   if(imageCol[i]==action[id].first)a=i;
   if(imageCol[i]==action[id].second)b=i;
  }
  if(a<0||b<0)throw runtime_error("mapping");
  auto P=paths(z,a,b);int best=id,mask=0;
  auto apply=[&](int w){
   for(int i=0;i<(int)P.size();i++)if(w>>i&1)for(int y:P[i])swap(z[y][a],z[y][b]);
  };
  for(int w=1;w<(1<<P.size())-1;w++){
   apply(w);int v=lookup(exceptions(z));apply(w);
   if(v<0)throw runtime_error("missing successor");
   if(v<best){best=v;mask=w;}
  }
  if(!mask)throw runtime_error("no descending path");
  apply(mask);steps++;
 }
 vector<vector<Vec>> send(n,vector<Vec>(n));Vec partner(n*k);
 iota(partner.begin(),partner.end(),0);
 for(const auto& r:z)for(int j=0;j<n;j++)send[r[j]/k][assigned[j]].push_back(r[j]);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  if(send[i][j].size()!=send[j][i].size())throw runtime_error("symmetry");
  for(int l=0;l<(int)send[i][j].size();l++){
   int u=send[i][j][l],v=send[j][i][l];partner[u]=v;partner[v]=u;
  }
 }
 Vec seen(n*k);
 for(int i=0;i<n*k;i++){
  if(partner[partner[i]]!=i||seen[(i/k)*k+hues[partner[i]]]++)throw runtime_error("final verification");
 }
 cout<<steps;for(auto v:partner)cout<<" "<<v;cout<<"\n";
}
int main(){
 if(!(cin>>n>>k)||n<1||n>12||k<=0||k>1000000)return 1;
 allmask=(1u<<n)-1;d=min(k%n,n-k%n);loadStrategy();Vec hues(n*k);
 while(cin>>hues[0]){for(int j=1;j<n*k;j++)if(!(cin>>hues[j]))return 1;solve(hues);}
}
