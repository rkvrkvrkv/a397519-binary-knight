// Exact search for the bounded profiles of Tri5.md. C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

using Row = array<int,7>; // 0..m-1 visible counts, m hidden
struct Profile {
    int H, m, L, r;
    Row b{}, left{};
    vector<Row> words;
    uint64_t nodes[13]{};
    int used[12]{};
    vector<vector<uint8_t>> good;
    vector<vector<vector<uint8_t>>> triple;
    void generate(int i,int remains,Row p) {
        if(i==m){
            if(remains>left[m])return;
            p[m]=remains; words.push_back(p);
            return;
        }
        for(int x=0;x<=remains;x++){
            p[i]=x;generate(i+1,remains-x,p);
        }
    }
    void prepare() {
        for(int i=0;i<m;i++)left[i]=12-b[i];
        left[m]=5*L;
        for(int i=0;i<m;i++)left[m]-=left[i];
        assert(left[m]>=0);
        generate(0,5,{});
        int N=words.size();
        if(H){
            good.assign(N,vector<uint8_t>(N));
            for(int i=0;i<N;i++)for(int j=0;j<N;j++){
                bool ok=true;int rank=r;
                for(int c=0;c<=m;c++){
                    int load=words[i][c]+words[j][c];
                    if(load>5)ok=false;
                    if(c<m)rank+=min(load,5-b[c]);
                }
                good[i][j]=(ok&&rank>=15);
            }
        }else{
            triple.assign(N,vector<vector<uint8_t>>(N,vector<uint8_t>(N)));
            for(int i=0;i<N;i++)for(int j=i;j<N;j++)for(int k=j;k<N;k++){
                bool ok=true;
                for(int c=0;c<m;c++)if(words[i][c]+words[j][c]+words[k][c]>5){ok=false;break;}
                triple[i][j][k]=ok;
            }
        }
    }
    void visit(int z,const vector<int>& candidates) {
        ++nodes[z];
        if(z==L){
            cerr<<"counterexample profile H="<<H<<"\n";
            for(int i=0;i<L;i++){for(int x:words[used[i]])cerr<<x;cerr<<"\n";}
            exit(1);
        }
        vector<int> next;
        for(size_t t=0;t<candidates.size();t++){
            int x=candidates[t];
            const Row& p=words[x];
            if(p[0]*(L-z)>left[0])break;
            if(z==0){
                bool sorted=true;
                for(int c=1;c<m;c++)if(b[c-1]==b[c]&&p[c-1]>p[c])sorted=false;
                if(!sorted)continue;
            }
            bool fits=true;
            for(int c=0;c<=m;c++)if(p[c]>left[c])fits=false;
            if(!fits)continue;
            for(int c=0;c<=m;c++)left[c]-=p[c];
            used[z]=x;
            next.clear();
            for(size_t s=t;s<candidates.size();s++){
                int y=candidates[s];
                bool out=H&&good[x][y];
                if(!H)for(int j=0;j<z&&!out;j++)out=triple[used[j]][x][y];
                for(int c=0;c<=m&&!out;c++)if(words[y][c]>left[c])out=true;
                if(!out)next.push_back(y);
            }
            visit(z+1,next);
            for(int c=0;c<=m;c++)left[c]+=p[c];
        }
    }
    void run(){
        prepare();vector<int> ids;
        for(int i=0;i<int(words.size());i++)ids.push_back(i);
        visit(0,ids);
        cout<<H<<" "<<m<<" "<<r<<" ";
        for(int c=0;c<m;c++)cout<<b[c];
        for(int i=0;i<=L;i++)cout<<" "<<nodes[i];
        cout<<"\n";
    }
};
void profiles(int H,int m,int t,int lo,int sum,Row b){
    if(t<m){
        for(int j=lo;j<=4;j++){
            b[t]=j;profiles(H,m,t+1,j,sum+j,b);
        }
        return;
    }
    int r=25-5*m+sum, L=12-H;
    if(H==1){
        if(r!=11&&r!=12)return;
        if(m==6&&r!=12)return;
    }else if(H==2){
        if(r<7||r>11)return;
    }else if(H==3){
        if(r<8||r>11)return;
    }
    if(12*m-sum>5*L)return;
    Profile p{H,m,L,r,b};p.run();
}
int main(){
    Profile first{0,5,12,0};first.run();
    for(int H=1;H<=3;H++)
        for(int m=3;m<=(H==1?6:4);m++)
            profiles(H,m,0,0,0,{});
}
