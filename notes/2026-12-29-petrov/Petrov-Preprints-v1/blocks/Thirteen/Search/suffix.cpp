#define main no_replay
#include "../decode.cpp"
#undef main
#include <ctime>
struct Solver{
 Target goal;
 vector<pair<Mat,int>> path;
 int steps=0,budget;
 set<Mat> seen;
 Solver(Mat a,int b):goal(a,n),budget(b){}
 bool win(Mat a,int depth){
    if(steps>=budget||!seen.insert(a).second)return false;
    ++steps;
    if(goal.larger(a)||Symmetry(a).check())return true;
    static const set<Mat> empty;
    if(steps<12){
        for(int i=1;i<n;i++)for(int j=0;j<i;j++){
            auto pair=bit(i)|bit(j);
            if(validate_move(a,pair,goal,empty)){path.push_back({a,pair});return true;}
        }
    }
    return depth&&explore(a,0,depth,all,{});
 }
 bool explore(const Mat&a,int z,int depth,mask_t rem,Target::Height h){
    if(steps>=budget||z+1==n)return false;
    for(int i=1;i<n;i++)for(int j=0;j<i;j++){
        if(h[i]!=h[j]||h[i]==0||h[i]==d)continue;
        auto pair=bit(i)|bit(j);
        Mat b=a;
        int x=0,y=0;
        for(int s=0;s<n;s++)if(pop(b[s]&pair)==1){
            if(rem&bit(s)){b[s]^=pair;++x;}else ++y;
        }
        if(!x||!y)continue;
        sort(b.begin(),b.begin()+n,greater<mask_t>());
        if(seen.count(b))continue;
        if(win(b,depth-1)){
            set<Mat> prev;
            for(auto& step:path)prev.insert(step.first);
            if(validate_move(a,pair,goal,prev)){path.push_back({a,pair});return true;}
            throw runtime_error("invalid intermediate");
        }
        if(steps>=budget)return false;
    }
    mask_t prev=0;
    for(auto u=rem;u;u&=u-1){
        auto x=a[first(u)];
        if(prev==x)continue;
        prev=x;
        if(goal.hist(x,h)!=goal.want[z])continue;
        auto q=h;
        for(auto v=x;v;v&=v-1)++q[first(v)];
        if(explore(a,z+1,depth,rem^low(u),q))return true;
    }
    return false;
 }
};
int main(int argc,char**argv){
 n=13;d=4;all=bit(n)-1;int total=0,solved=0;Mat a{};
 while(cin>>a[0]){
    for(int i=1;i<n;i++)cin>>a[i];
    Solver s(a,atoi(argv[1]));bool ok=s.win(a,atoi(argv[2]));
    if(ok)++solved;
    for(int i=0;i<n;i++)cout<<a[i]<<" ";
    cout<<(ok?int(s.path.size()):-1)<<"\n";
    for(auto&b:s.path){for(int i=0;i<n;i++)cout<<b.first[i]<<" ";cout<<b.second<<"\n";}
    if((++total)%20==0)cerr<<total<<" solved "<<solved<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 cerr<<total<<" solved "<<solved<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
}
