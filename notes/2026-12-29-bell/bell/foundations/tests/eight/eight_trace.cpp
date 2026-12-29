// Optional proof compressor. Reads mNN.cnf and mNN.cnf.rup, writes
// mNN.cnf.trace. The standalone Python checker verifies the final traces.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Tracer {
    int n,m;
    vector<vector<int>> clauses,occ,links;
    vector<int> singles,source,val,trail,marked;
    int emptyid=-1;
    void append(const vector<int>& C){
        int id=clauses.size();
        if(C.empty())emptyid=id;
        if(C.size()==1)singles.push_back(id);
        for(int x:C)occ[n+x].push_back(id);
        clauses.push_back(C);
    }
    Tracer(string file){
        ifstream f(file);string a,b;f>>a>>b>>n>>m;
        if(!f||a!="p"||b!="cnf"||n<=0||m<=0)throw 1;
        occ.resize(2*n+1);source.resize(n+1);val.resize(2*n+1);marked.resize(n+1);
        for(int i=0;i<m;++i){
            vector<int> C;int u;
            while((f>>u)&&u)C.push_back(u);
            if(!f)throw 2;
            append(C);
        }
        ifstream g(file+".rup");
        while(emptyid<0){
            vector<int> C;int x;
            while((g>>x)&&x)C.push_back(x);
            if(!g)throw 3;
            auto id=conflict(C);
            if(id<0)throw 4;
            links.push_back(chain(id));
            append(C);
        }
        write(file+".trace");
    }
    void assign(int x,int id){
        val[n+x]=1;val[n-x]=-1;source[abs(x)]=id;trail.push_back(x);
    }
    int conflict(const vector<int>& C){
        fill(val.begin(),val.end(),0);
        trail.clear();
        for(int x:C){
            if(val[n+x]>0)throw 5;
            if(!val[n+x])assign(-x,-1);
        }
        for(int id:singles){
            int x=clauses[id][0];
            if(val[n+x]<0)return id;
            if(!val[n+x])assign(x,id);
        }
        for(int k=0;k<int(trail.size());++k){
            for(int id:occ[n-trail[k]]){
                bool done=false;int free=0;
                for(int y:clauses[id]){
                    if(val[n+y]>0){done=true;break;}
                    if(val[n+y]==0){
                        if(free){done=true;break;}
                        free=y;
                    }
                }
                if(done)continue;
                if(!free)return id;
                assign(free,id);
            }
        }
        return -1;
    }
    vector<int> chain(int id){
        fill(marked.begin(),marked.end(),0);
        vector<int> path{id};
        for(int x:clauses[id])marked[abs(x)]=1;
        for(auto it=trail.rbegin();it!=trail.rend();++it){
            int t=abs(*it),k=source[t];
            if(!marked[t]||k<0)continue;
            path.push_back(k);
            for(int x:clauses[k])marked[abs(x)]=1;
        }
        reverse(path.begin(),path.end());
        return path;
    }
    void write(string dst){
        ofstream g(dst);
        vector<int> keep(clauses.size());
        keep[emptyid]=1;
        for(int k=emptyid;k>=m;--k)if(keep[k])for(int j:links[k-m])keep[j]=1;
        for(int k=0;k<m;++k)keep[k]=k+1;
        int count=0,total=0;
        for(int k=m;k<=emptyid;++k)if(keep[k]){
            keep[k]=m+(++count);
            for(int x:clauses[k])g<<x<<" ";
            g<<"0";
            for(int j:links[k-m]){g<<" "<<keep[j];++total;}
            g<<" 0\n";
        }
        if(!g)throw 6;
        cout<<dst<<" "<<count<<" additions "<<total<<" hints"<<endl;
    }
};
int main(int argc,char**argv){
    for(int i=1;i<argc;++i)Tracer T(argv[i]);
}
