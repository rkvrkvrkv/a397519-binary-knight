// Five active answers. Direct finite proof using bit masks and an ordered partition.
// Compile with c++ -std=c++17 -O3 audit5order.cpp -o audit5order
// No external libraries or solvers. Exit status zero certifies no model.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
constexpr int S=31;
int pc(int a){int n=0;while(a){n++;a&=a-1;}return n;}
struct Record{ int target, first, second, options; };
// A record is selected jointly for all available answers of minimum shift.
// Its target is a set of two or three low answers in the original column.
// first,second are the low sets of the other two labels.
bool compatible(Record a,Record b){
 if(!(a.options & b.target) || !(b.options & a.target))return true;
 int d=a.first&~b.first,e=a.second&~b.second;
 int f=b.first&~a.first,g=b.second&~a.second;
 int x=pc(d)+pc(e),y=pc(f)+pc(g);
 if(x<3||y<3)return false;
 if(x+y>6 || !(a.target&b.target))return true;
 // Exactly two extras, and at least one common target.
 if(pc(d)==pc(f))return false; // Both extras in the same column.
 if(pc(d)==2)return (d^e)==(g^f) || (pc(a.first)==3&&pc(b.second)==3);
 return (e^d)==(f^g) || (pc(a.second)==3&&pc(b.first)==3);
}
using List=array<int,34>;
struct Choice{
 uint64_t used;
 List keep;
};
struct Search{
 array<vector<Choice>,34> items;
 List initial{};
 int count=0;
 uint64_t nodes=0;
 bool visit(List pool){
   nodes++;
   int choice=-1,minimum=99;
   for(int i=0;i<count;i++)if(pool[i]!=-1){
      if(!pool[i])return false;
      int k=pc(pool[i]);
      if(k<minimum){minimum=k;choice=i;}
   }
   if(choice<0)return true;
   for(int bit=1,k=0; bit<=pool[choice];bit*=2,k++)if(bit&pool[choice]){
      const auto& pick=items[choice][k];List next{};
      for(int i=0;i<count;i++)
          next[i]=(pool[i]==-1 || ((uint64_t(pick.used)>>i)&1)) ? -1: (pool[i]&pick.keep[i]);
      if(visit(next))return true;
      pool[choice]^=bit;
   }
   return false;
 }
 bool run(vector<int> needs,int hY,int hW,int order){
   array<vector<Record>,34> offers;
   vector<pair<int,int>> req;
   for(int b:needs)for(int i=0;i<5;i++)if(!((b>>i)&1))req.emplace_back(b,1<<i);
   count=int(req.size());
   if(count>34)throw runtime_error("too many needs");
   for(int b:needs)for(int l=1;l<=S;l++)if(!(l&b))for(int m=1;m<=S;m++){
     if((m&b)||!(m&l)||pc(m|l)<2)continue;
     if(hY>=0&&pc(l)==3&&b!=hY)continue;
     if(hW>=0&&pc(m)==3&&b!=hW)continue;
     int p=l&m;
     if(order==-1){ // No answer-switch inference. Treat each incidence separately.
       for(int j=0;j<count;j++)if(req[j].first==b&&(req[j].second&p))
         offers[j].push_back({b,l,m,req[j].second});
     }else{
       int first=0;while(!((p>>first)&1))first++;
       // Points are sorted by shift. A set bit of order signifies a strict jump.
       int jump=first;while(jump<4 && !((order>>jump)&1))jump++;
       p &= (1<<(jump+1))-1;
       for(int j=0;j<count;j++)if(req[j].first==b&&(req[j].second&p))
         offers[j].push_back({b,l,m,p});
     }
   }
   for(int i=0;i<count;i++){
     if(offers[i].size()>15)throw runtime_error("too many choices");
     initial[i]=(1<<offers[i].size())-1;
     for(auto a:offers[i]){
        Choice c{};
        for(int j=0;j<count;j++){
           if(a.target==req[j].first&&(a.options&req[j].second))c.used |= uint64_t(1)<<j;
           for(int k=0;k<int(offers[j].size());k++)
             if(compatible(a,offers[j][k]))c.keep[j]|=1<<k;
        }
        items[i].push_back(c);
     }
   }
   return visit(initial);
 }
};
int main(){
 vector<int> pairs;for(int b=1;b<=S;b++)if(pc(b)==2)pairs.push_back(b);
 for(int b:{5,12}){
   vector<int> needs=pairs;needs.push_back(S^3);needs.push_back(S^b);
   Search search;if(search.run(needs,-1,-1,-1))return 1;
   cout<<"two marked pairs 3 "<<b<<" excluded, nodes "<<search.nodes<<endl;
 }
 vector<int> marks=pairs;marks.insert(marks.begin(),0);
 for(int order=0;order<16;order++){
   bool ok[11][11][11]{};uint64_t calls=0;
   int possibleEmpty=0,possibleMarked=0;
   for(int j=0;j<=10;j++)for(int k=j;k<=10;k++){
     for(int i=0;i<=10;i++){
       vector<int> need=pairs;
       if(i)need.push_back(S^marks[i]);
       Search search; bool b=search.run(need,marks[j],marks[k],order);
       calls+=search.nodes;
       ok[i][j][k]=ok[i][k][j]=b;
       if(b){if(i)possibleMarked++;else possibleEmpty++;}
       if(!i&&!b)break;
     }
   }
   int survivors=0;
   for(int i=0;i<=10;i++)for(int j=i;j<=10;j++)for(int k=j;k<=10;k++)
     if(ok[i][j][k]&&ok[j][i][k]&&ok[k][i][j])survivors++;
   int rank=0;cout<<rank;for(int t=0;t<4;t++)cout<<(rank+=((order>>t)&1));
   cout<<" local "<<possibleEmpty<<" "<<possibleMarked<<" global "<<survivors<<" nodes "<<calls<<endl;
   if(survivors)return 1;
 }
 cout<<"PASS\n";
}

