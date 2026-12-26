// Additional direct check of local tests on complete tables. Not needed by
// paired_alt.cpp. Build: g++ -std=c++20 -O3 paired_oracle.cpp -o paired_oracle
#define main paired_main
#include "paired_alt.cpp"
#undef main
#include <map>
#include <random>
#include <functional>
#include <sstream>
#include <fstream>
using namespace std;
mt19937 rng(974351);
U ntables,good,bad,pending_calls;
map<Vec,int> row_id;

// Literal lambda(S) from equation (9), without using any column subsets.
vector<int> literal(){
    vector<int> q(1<<L);
    vector<Vec> acc(1<<L);
    for(int S=0;S<(1<<L);S++){
        if(S){
            int i=countr_zero(unsigned(S));
            auto& a=types[prefix[i]].row;
            for(int c=0;c<m;c++)acc[S][c]=acc[S&(S-1)][c]+a[c];
        }
        int val=25+2*L-sum_D-2*pc(S);
        for(int c=0;c<m;c++)val+=min(full_D[c],acc[S][c]);
        q[S]=val;
    }
    for(int i=0;i<L;i++)for(int S=0;S<1<<L;S++)q[S]=min(q[S],q[S|(1<<i)]);
    return q;
}
bool compatible(int i,int j){
    Vec y{};
    for(int c=0;c<m;c++)y[c]=types[prefix[i]].row[c]+types[prefix[j]].row[c];
    sort(y.begin(),y.end(),greater<int>());
    if(y[0]>7)return false;
    if(L<10)return y[0]+y[1]<=12&&accumulate(y.begin()+1,y.begin()+m,0)>=2;
    for(int t=0;t<L;t++)if(t!=i&&t!=j){
        Vec v{};
        for(int c=0;c<m;c++)v[c]=types[prefix[i]].row[c]+types[prefix[j]].row[c]+types[prefix[t]].row[c];
        sort(v.begin(),v.end(),greater<int>());
        if(v[0]+v[1]>=20)return false;
    }
    return true;
}
void check_sample(){
    auto q=literal();
    bool ok=false;
    for(int i=0;i<L;i++)for(int j=0;j<i;j++){
        int a=prefix[i],b=prefix[j];
        bool works=q[(1<<i)|(1<<j)]>=15&&compatible(i,j);
        auto& r=pairs[i*(i-1)/2+j];
        if(works){ok=true;good++;}else{
            bad++;assert(neighbors[a][b]&&neighbors[b][a]);
        }
        bool moving=prepare(i,j);
        if(!moving)assert(!works);
        else for(int depth=i+1;depth<=L;depth++){
            pending_calls++;
            Set future;
            bool witness_done=witness(r,depth,future);
            if(depth==L)assert(witness_done==!works);
            if(witness_done)assert(!works);
            if(!witness_done&&!works){
                bool possible=false;
                for(int u=depth;u<L;u++)if(future[prefix[u]])possible=true;
                assert(possible);
            }
        }
    }
    assert(ok);
    ntables++;
}
void run(){
    sum_D=accumulate(full_D.begin(),full_D.begin()+m,0);
    omega=2*L+7;
    initial.fill(0);
    vector<int> pool;
    for(int i=0;i<m;i++)initial[i]=full_D[i]+5;
    if(W0>m)initial[m]=7*L-5*m-sum_D;
    for(int c=0;c<W0;c++)for(int j=0;j<initial[c];j++)pool.push_back(c);
    assert(int(pool.size())==7*L);
    make_tests();
    row_id.clear();
    for(int j=0;j<(int)types.size();j++)row_id[types[j].row]=j;
    for(int t=0;t<40;t++){
        if(t%10==0)sort(pool.begin(),pool.end());
        else if(t%10<=6){
            for(int x=0;x<t%10;x++)swap(pool[rng()%pool.size()],pool[rng()%pool.size()]);
        }else shuffle(pool.begin(),pool.end(),rng);
        for(int i=0;i<L;i++){
            Vec v{};
            for(int z=0;z<7;z++)v[pool[7*i+z]]++;
            prefix[i]=row_id.at(v);
            neighbors[prefix[i]]=possible_partners(prefix[i]);
        }
        shuffle(prefix,prefix+L,rng);
        check_sample();
    }
}
int main(int argc,char**argv){
    assert(argc==2);
    ifstream f(argv[1]);assert(f);
    string s;
    int last=0,count=0;
    while(getline(f,s)){
        if(s.empty()||s[0]=='P')continue;
        istringstream t(s);
        string ds;
        t>>L>>m>>ds;
        assert(t&&int(ds.size())==m);
        W0=m+(L!=11);
        if(last!=W0){init_types();last=W0;}
        for(int i=0;i<m;i++)full_D[i]=ds[m-1-i]-'0';
        run();count++;
    }
    assert(count==239);
    cout<<count<<" profiles, "<<ntables<<" tables, "<<good<<" useful and "<<bad
        <<" useless pairs, "<<pending_calls<<" prefix tests. PASS\n";
}
