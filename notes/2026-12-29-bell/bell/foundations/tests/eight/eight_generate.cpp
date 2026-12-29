// Small clause learning solver for generating unit-refutation certificates.
#include <fstream>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <string>
#include <vector>
using namespace std;
struct Solver {
    int n,m;
    vector<vector<int>> clauses,occ;
    vector<int> val,reason,level,trail,phase,seen;
    vector<double> score;
    ofstream output;
    int dep=0,q=0,cnt=0;
    double addweight=1;
    Solver(string file):output(file+".rup"){
        ifstream f(file); string a,b;f>>a>>b>>n>>m;
        if(!f || a!="p" || b!="cnf" || n<=0||m<=0 || !output)throw 1;
        occ.resize(2*n+1);val.resize(2*n+1);reason.resize(n+1);level.resize(n+1);
        phase.resize(n+1,1);seen.resize(n+1);score.resize(n+1);
        for(int i=0;i<m;i++){
            int u;vector<int> C;
            while((f>>u)&&u!=0){
                assert(-n<=u&&u<=n);
                C.push_back(u);
            }
            if(!f)throw 2;
            add(C);
            for(int x:C)score[abs(x)]+=0.01/C.size();
        }
    }
    void add(const vector<int>& C){
        for(int u:C)occ[n+u].push_back(clauses.size());
        clauses.push_back(C);
    }
    void push(int x,int source){
        assert(!val[n+x]);
        val[n+x]=1;val[n-x]=-1;level[abs(x)]=dep;reason[abs(x)]=source;trail.push_back(x);
        phase[abs(x)]=x>0?1:-1;
    }
    int propagate(){
        while(q<int(trail.size())){
            int x=trail[q++];
            for(int id:occ[n-x]){
                int u=0;
                bool ok=false;
                for(int y:clauses[id]){
                    if(val[n+y]>0){ok=true;break;}
                    if(val[n+y]==0){
                        if(u){ok=true;break;}
                        u=y;
                    }
                }
                if(ok)continue;
                if(!u)return id;
                push(u,id);
            }
        }
        return -1;
    }
    void back(int target){
        while(!trail.empty()&&level[abs(trail.back())]>target){
            int x=trail.back();trail.pop_back();val[n+x]=val[n-x]=0;
        }
        q=trail.size();
        dep=target;
    }
    bool redundant(int t){
        int id=reason[t];
        if(id<0)return false;
        for(int x:clauses[id]){
            int v=abs(x);
            if(v==t||level[v]==0||seen[v]==cnt)continue;
            if(!redundant(v))return false;
            seen[v]=cnt;
        }
        return true;
    }
    void learn(int id){
        vector<int> clause;
        int k=trail.size(),waiting=0,skip=0,target=0;
        ++cnt;
        for(;;){
            for(int x:clauses[id]){
                int t=abs(x);
                if(t==skip || seen[t]==cnt || level[t]==0)continue;
                assert(val[n+x]<0);
                seen[t]=cnt;score[t]+=addweight;
                if(level[t]==dep)++waiting;
                else {clause.push_back(x);target=max(target,level[t]);}
            }
            assert(waiting>0);
            do {--k;assert(k>=0);skip=abs(trail[k]);}while(seen[skip]!=cnt);
            if(--waiting==0)break;
            id=reason[skip];assert(id>=0);
        }
        clause.erase(remove_if(clause.begin(),clause.end(),[&](int x){return redundant(abs(x));}),clause.end());
        target=0;
        for(int x:clause)target=max(target,level[abs(x)]);
        int unit=-trail[k];clause.push_back(unit);
        for(int x:clause)output<<x<<" ";
        output<<"0\n";
        add(clause);back(target);push(unit,int(clauses.size())-1);
        addweight*=1.05;
        if(addweight>1e50){addweight*=1e-50;for(double &s:score)s*=1e-50;}
    }
    int run(){
        for(int i=0;i<m;++i){
            if(clauses[i].empty())return 0;
            if(clauses[i].size()==1){
                int u=clauses[i][0];
                if(val[n+u]<0)return 0;
                if(!val[n+u])push(u,i);
            }
        }
        for(;;){
            int id=propagate();
            if(id>=0){
                if(!dep)return 0;
                learn(id);continue;
            }
            int var=0;double weight=-1;
            for(int i=1;i<=n;++i)if(val[n+i]==0&&score[i]>weight){var=i;weight=score[i];}
            if(!var)return 1;
            ++dep;push(var*phase[var],-1);
        }
    }
};
int main(int argc,char**argv){
    for(int i=1;i<argc;++i){
        Solver S(argv[i]);int res=S.run();
        if(!res)S.output<<"0\n";
        cout<<argv[i]<<" "<<(res?"SAT":"UNSAT")<<" "<<S.cnt<<endl;
    }
}
