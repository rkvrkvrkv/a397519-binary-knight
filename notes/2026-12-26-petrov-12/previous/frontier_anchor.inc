// A projection of the two halves on the nine rows outside the triple.
// Work with all 3-uniform multihypergraphs of the given degrees.
// Every position has six distinguishable columns, but their order
// does not matter for membership in the projected family.
#include <map>
#include <bitset>
#include <numeric>
struct Anchored {
    using Graph=array<int,6>;
    using Degrees=array<int,9>;
    using Pool=bitset<640>;
    using Response=array<int,3>;
    using Requirement=vector<Response>;
    vector<vector<Requirement>> rules;
    vector<Graph> G;
    map<Graph,int> ids;
    Degrees x;
    int m,u,v;
    Pool full;
    vector<Pool> forbidden;
    vector<vector<int>> generators;
    ProfileGoal target;
    explicit Anchored(Mat a):target(a){
        for(int i=0;i<3;i++)demand(a[i]==4032,"bad triple");
        stable_sort(a.begin()+3,a.end(),[](mask_t i,mask_t j){
            return pop(i&4032)>pop(j&4032);
        });
        for(int i=0;i<9;i++)x[i]=pop(a[3+i]&4032);
        build({},0,1,x);
        m=int(G.size());
        demand(m>0&&m<=640,"graph list size");
        forbidden.resize(m);
        rules.resize(m);
        auto start=pair_of(a);u=start.first;v=start.second;
        for(int i=0;i<m;i++){full.set(i);requirements(i);}
        for(int j=0;j<8;j++)if(x[j]==x[j+1]){
            vector<int> gen;
            for(auto g:G){
                for(auto& col:g)if(((col>>j)^(col>>(j+1)))&1)col^=3<<j;
                sort(g.begin(),g.end());
                gen.push_back(ids.at(g));
            }
            generators.push_back(gen);
        }
        // Check direct exits once per orbit of pairs.
        vector<Pool> seen(m);
        int exits=0,classes=0;
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(!seen[i][j]){
            orbit(i,j,seen);
            auto a=join(i,j);
            ++classes;
            if(target.larger(a)||Symmetry(a).check()){orbit(i,j,forbidden);++exits;}
        }
        cout<<"graphs="<<m<<" classes="<<classes<<" direct="<<exits;
    }
    void build(Graph g,int k,int minimum,Degrees d){
        if(k==6){
            for(int t:d)demand(t==0,"wrong degree");
            ids[g]=int(G.size());G.push_back(g);return;
        }
        for(int c=minimum;c<512;++c)if(pop(c)==3){
            Degrees y=d;bool ok=true;
            for(int j=0;j<9;j++){
                y[j]-=(c>>j)&1;
                if(y[j]<0||y[j]>5-k){ok=false;break;}
            }
            if(ok){g[k]=c;build(g,k+1,c,y);}
        }
    }
    pair<int,int> pair_of(const Mat& a)const{
        for(int i=0;i<3;i++)demand(a[i]==4032,"bad seed triple");
        Graph p{},q{};
        for(int j=0;j<9;j++){
            int z=a[j+3];
            demand(z>=0&&z<4096&&pop(z)==6&&pop(z&4032)==x[j],"seed degrees");
            for(int k=0;k<6;k++){
                if(z&(1<<(11-k)))p[k]|=1<<j;
                if(!(z&(1<<(5-k))))q[k]|=1<<j;
            }
        }
        sort(p.begin(),p.end());sort(q.begin(),q.end());
        return {ids.at(p),ids.at(q)};
    }
    Mat join(int i,int j)const{
        Mat a{4032,4032,4032};
        for(int t=0;t<9;t++){
            for(int k=0;k<6;k++){
                if(G[i][k]&(1<<t))a[t+3]|=1<<(11-k);
                if(!(G[j][k]&(1<<t)))a[t+3]|=1<<(5-k);
            }
        }
        return a;
    }
    void orbit(int i,int j,vector<Pool>& marked)const{
        vector<pair<int,int>> queue;
        auto push=[&](int a,int b){
            if(!marked[a][b]){marked[a].set(b);queue.emplace_back(a,b);}
        };
        push(i,j);
        for(size_t k=0;k<queue.size();k++){
            auto [a,b]=queue[k];
            push(b,a);
            for(const auto& s:generators)push(s[a],s[b]);
        }
    }
    void requirements(int i){
        const auto& g=G[i];
        for(int p=0;p<6;p++)for(int q=0;q<p;q++){
            auto a=g[p]&~g[q],b=g[q]&~g[p];
            if(pop(a)<2)continue;
            vector<int> z;
            for(int t=b;t;t&=t-1)z.push_back(low(t));
            Requirement choices;
            do{
                Response support={i,i,i};
                int j=0;
                for(int t=a;t;t&=t-1){
                    int toggled=low(t)|z[j];
                    auto next=g;
                    next[p]^=toggled;next[q]^=toggled;
                    sort(next.begin(),next.end());
                    support[j++]=ids.at(next);
                }
                choices.push_back(support);
            }while(next_permutation(z.begin(),z.end()));
            rules[i].push_back(choices);
        }
    }
    bool safe(int i,const Pool& allowed)const{
        for(const auto& req:rules[i]){
            bool ok=false;
            for(auto& p:req)if(allowed[p[0]]&&allowed[p[1]]&&allowed[p[2]]){ok=true;break;}
            if(!ok)return false;
        }
        return true;
    }
    Pool core(Pool active)const{
        bool change=true;
        while(change){
            change=false;
            for(int i=0;i<m;i++)if(active[i]&&!safe(i,active)){
                active.reset(i);change=true;
            }
        }
        return active;
    }
    bool impossible()const{
        Pool a=full,b=full;
        while(true){
            Pool old_a=a,old_b=b;
            a=core(a&~forbidden[v]);
            b=core(b&~forbidden[u]);
            if(!a[u]||!b[v])return true;
            for(int i=0;i<m;i++)if(a[i]&&!core(b&~forbidden[i])[v])a.reset(i);
            for(int i=0;i<m;i++)if(b[i]&&!core(a&~forbidden[i])[u])b.reset(i);
            if(a==old_a&&b==old_b)return false;
        }
    }
};
void anchor_case(const Mat& root,int records,istream& input,int& line_no){
    Anchored game(root);
    for(int j=0;j<records;j++){
        string line;
        demand(bool(getline(input,line)),"missing anchored record");
        ++line_no;
        istringstream row(line);
        Mat b{};int k;
        for(auto& x:b)demand(bool(row>>x),"incomplete anchored matrix");
        demand(bool(row>>k)&&k>0&&k<1000000,"anchored clause count");
        row>>ws;
        demand(row.eof(),"extra anchored fields");
        auto [a0,b0]=game.pair_of(b);
        Simultaneous().verify(input,line_no,k,b,game.target,{});
        game.orbit(a0,b0,game.forbidden);
    }
    cout<<" seeds="<<records<<endl;
    demand(game.impossible(),"insufficient anchored exclusions");
}
