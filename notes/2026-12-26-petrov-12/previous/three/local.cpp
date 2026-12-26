// Small d=3 games. Generate proof DAGs; check separately with local_check.py.
// Rows 0..4 live in a local square (0..3 for type 8).
// Rows 5,6 precede the square. Rows 7,8,9 are later, named as needed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using C=array<int,5>;
struct Node{
    C board;
    int depth=-1,action=-1;
    struct Move{int p,q;vector<vector<int>> next;};
    vector<Move> options;
};
struct Local{
    int type,L,n; C root{};
    map<C,int> ids;
    vector<Node> nodes;
    Local(int t,int l):type(t),L(l),n(t==8?4:5){
        root[0]=5|32;root[1]=9|(1<<L);
        if(t<=2){
            root[2]=14;root[3]=18|128;
            root[4]=(t==0?20|128:t==1?20|256:4|128|512);
        }else{
            root[2]=10|(t==3||t==4?16:128);
            root[3]=t==8?14:22;
            int side[]={28,140,152,392,280,0};
            root[4]=side[t-3];
        }
    }
    bool terminal(C c){
        // c already sorted. Try all permutations of the selected columns.
        do{
            int cmp=0;
            for(int r:{5,6,0,1}){
                for(int j=0;j<n&&!cmp;j++)
                    cmp=((c[j]>>r)&1)-((root[j]>>r)&1);
                if(cmp)break;
            }
            if(cmp>0)return true;
            if(!cmp){
                int U=c[0]&~99,V=c[1]&~99,hot=c[2]|c[3],both=c[2]&c[3];
                if(U&V)return true;
                if(type<=2){
                    if(U&both)return true;
                    if((U&hot)&&(V&both))return true;
                    if((U&c[4])&&(V&c[4])&&
                       (((U&c[2])&&(V&c[2]))||((U&c[3])&&(V&c[3]))))return true;
                }else if((U&both)&&(V&hot))return true;
            }
            bool ok=true;
            for(int j=0;j<n;j++){
                if((c[j]^(root[j]))&~((1<<n)-1))ok=false;
                for(int h=0;h<j;h++)if(((c[j]>>h)^(c[h]>>j))&1)ok=false;
            }
            if(ok){
                if(c[0]&1)return true;
                if(type>=2&&type<8&&(c[0]&2))
                    for(int j=1;j<5;j++)if((c[1]&(1<<j))&&
                      ((c[j]&(1|(1<<j)))||(c[j]&c[0]&28)))return true;
            }
        }while(next_permutation(c.begin(),c.begin()+n));
        return false;
    }
    int index(C c){
        sort(c.begin(),c.begin()+n);
        auto it=ids.find(c);if(it!=ids.end())return it->second;
        int i=int(nodes.size());ids[c]=i;
        nodes.push_back({c,terminal(c)?0:-1,-1,{}});
        return i;
    }
    void expand(int i){
        C a=nodes[i].board;
        for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){
            vector<int>x,y;
            for(int z=0;z<10;z++){
                if(a[p]&~a[q]&(1<<z))x.push_back(1<<z);
                if(a[q]&~a[p]&(1<<z))y.push_back(1<<z);
            }
            if(x.size()<2)continue;
            Node::Move m{p,q,{}};
            do{
                vector<int> response;
                for(size_t z=0;z<x.size();z++){
                    C b=a;b[p]^=x[z]|y[z];b[q]^=x[z]|y[z];
                    response.push_back(index(b));
                }
                m.next.push_back(move(response));
            }while(next_permutation(y.begin(),y.end()));
            nodes[i].options.push_back(move(m));
        }
    }
    void search(){
        index(root);
        for(int i=0;i<int(nodes.size());i++)if(nodes[i].depth<0)expand(i);
        for(int h=1;nodes[0].depth<0;h++){
            int progress=0;
            for(auto&v:nodes)if(v.depth<0){
                for(int k=0;k<int(v.options.size());k++){
                    bool ok=true;
                    for(auto&reply:v.options[k].next){
                        bool won=false;
                        for(int s:reply)if(nodes[s].depth>=0&&nodes[s].depth<h)won=true;
                        if(!won){ok=false;break;}
                    }
                    if(ok){v.depth=h;v.action=k;progress++;break;}
                }
            }
            if(!progress)throw runtime_error("uncovered case");
        }
    }
    set<int> printed;
    void write(int i){
        if(!nodes[i].depth||!printed.insert(i).second)return;
        auto& m=nodes[i].options[nodes[i].action];
        for(auto&reply:m.next){
            int best=-1;
            for(int s:reply)if(nodes[s].depth>=0&&(best<0||nodes[s].depth<nodes[best].depth))best=s;
            if(best<0||nodes[best].depth>=nodes[i].depth)throw runtime_error("cycle");
            write(best);
        }
        for(int j=0;j<n;j++)cout<<nodes[i].board[j]<<" ";
        cout<<m.p<<" "<<m.q<<"\n";
    }
    void run(){
        search();cout<<"game "<<type<<" "<<L<<"\n";write(0);
        cerr<<"type "<<type<<" L "<<L<<" depth "<<nodes[0].depth<<" moves "<<printed.size()<<"\n";
    }
};
int main(){
    for(int t=0;t<=8;t++)for(int l=5;l<=6;l++){Local g(t,l);g.run();}
}

