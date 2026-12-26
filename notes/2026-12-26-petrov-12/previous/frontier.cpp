// Replay the complete elimination certificate for (n,d)=(12,6).
// The list of roots is the output of stripes 6 0 remaining.
#define main stripes_main
#include "stripes.cpp"
#undef main
struct ProfileGoal{
    using Heights=array<int,MAX_N>;
    array<unsigned,MAX_N> goal{};
    // A seven-digit number in base 16. The most significant
    // nonzero digit is the count in the highest available group.
    static unsigned code(mask_t row,const Heights& h){
        unsigned sum=0;
        for(auto v=row;v;v&=v-1)sum+=1u<<(4*h[first(v)]);
        return sum;
    }
    static array<unsigned,MAX_N> profile(const Mat& b,bool canonical){
        Heights h{};
        array<unsigned,MAX_N> out{};
        for(int i=0;i<n;i++){
            auto row=b[i];
            demand((row&~all)==0&&pop(row)==d,"row");
            out[i]=code(row,h);
            for(auto x=row;x;x&=x-1){
                int j=first(x);
                demand(++h[j]<=d,"excessive height");
            }
            if(canonical)demand(is_sorted(h.begin(),h.end()),"prefix out of order");
        }
        for(int v:h)demand(v==d,"column");
        return out;
    }
    explicit ProfileGoal(const Mat& a):goal(profile(a,true)){}
    bool visit(const Mat& b,mask_t rows,Heights h,int level)const{
        if(!rows)return false;
        mask_t equal=0,prev=0;
        for(auto v=rows;v;v&=v-1){
            auto r=b[first(v)];
            if(r==prev)continue;
            prev=r;
            auto next=code(r,h);
            if(next>goal[level])return true;
            if(next==goal[level])equal|=low(v);
        }
        for(auto v=equal;v;v&=v-1){
            auto next=h;
            for(auto x=b[first(v)];x;x&=x-1)++next[first(x)];
            if(visit(b,rows^low(v),next,level+1))return true;
        }
        return false;
    }
    bool larger(Mat b)const{
        if(visit(b,all,{},0))return true;
        if(2*d!=n)return false;
        for(auto& v:b)v^=all;
        return visit(b,all,{},0);
    }
};
#define Target ProfileGoal
#include "frontier_joint.inc"
#undef Target
#include "frontier_anchor.inc"

int cartesian(const char* file){
    // No profile can beat six identical rows followed by six
    // forced complementary rows. This mode verifies symmetry alone.
    const Mat limit={4032,4032,4032,4032,4032,4032,63,63,63,63,63,63};
    ProfileGoal target(limit);
    ofstream out(file);
    int line_no=0;
    string line;
    set<Mat> seen;
    while(getline(cin,line)){
        ++line_no;
        istringstream row(line);
        Mat b{};int k;
        for(auto& v:b)demand(bool(row>>v),"bad cartesian root");
        demand(bool(row>>k)&&k>0&&k<100000,"bad clause count");
        row>>ws;
        demand(row.eof()&&seen.insert(b).second,"duplicate or malformed cartesian record");
        ProfileGoal::profile(b,false);
        Simultaneous().verify(cin,line_no,k,b,target,{});
        for(int i=0;i<n;i++)out<<b[i]<<(i+1==n?'\n':' ');
    }
    out.close();demand(bool(out),"output");
    cout<<"cartesian="<<seen.size()<<" clauses="<<total_clauses<<" matchings="<<total_pairings<<" nodes="<<branch_visits<<"\n";
    return 0;
}

int main(int argc,char** argv){
    if(argc!=3){
        cerr<<"usage: frontier roots.txt remainder.txt < proof.txt\n";
        return 2;
    }
    n=12;d=6;all=bit(n)-1;
    if(string(argv[1])=="cart")return cartesian(argv[2]);
    ifstream roots(argv[1]);
    demand(bool(roots),"roots file unavailable");
    vector<Mat> list;
    set<Mat> distinct;
    Mat a{};
    while(roots>>a[0]){
        for(int j=1;j<n;++j)demand(bool(roots>>a[j]),"incomplete root");
        ProfileGoal::profile(a,true);
        demand(distinct.insert(a).second,"duplicate root");
        list.push_back(a);
    }
    demand(roots.eof()&&list.size()==34618,"unexpected root set");
    int line_no=0;
    int anchored=0,changed=0,direct=0,cleared=0,analytic=0;
    int left[MAX_N][MAX_N]{},removed[MAX_N][MAX_N]{};
    string line;
    vector<bool> done(list.size());
    while(getline(cin,line)){
        ++line_no;
        istringstream row(line);
        int id,k;
        demand(bool(row>>id>>k)&&id>=0&&size_t(id)<list.size()&&k>=-1000000&&k<=1000000,"invalid proof header");
        demand(!done[id],"duplicate proof");
        auto& root=list[id];
        if(k<0){
            row>>ws;
            demand(row.eof(),"extra anchor header fields");
            cout<<"id="<<id<<" ";
            anchor_case(root,-1-k,cin,line_no);
            done[id]=true;
            ++anchored;++cleared;
            continue;
        }
        ProfileGoal target(root);
        Mat b=root;
        row>>ws;
        if(!row.eof()){
            for(auto& m:b)demand(bool(row>>m),"bad alternative matrix");
            row>>ws;
            demand(row.eof(),"extra fields");
            demand(ProfileGoal::profile(b,false)==target.goal,"unreachable profile");
            ++changed;
        }
        if(k)Simultaneous().verify(cin,line_no,k,b,target,{});
        else{
            demand(target.larger(b)||Symmetry(b).check(),"unproved direct exit");
            ++direct;
        }
        done[id]=true;
        ++cleared;
    }
    demand(cin.eof(),"failed to read certificate");
    ofstream output(argv[2]);
    for(size_t j=0;j<list.size();++j){
        auto& root=list[j];int r=count(root.begin(),root.end(),root[0]);
        demand(2<=r&&r<d,"bad multiplicity");
        int t=pop(root[0]&~root[r]);
        demand(t>0&&t<r,"bad distance");
        if(r<3 || (r==3 && t==2) || (r==4 && t>=2) ||
           (r==3 && t==1 && root[4]<3672) || (r==5 && t==4 && root[6]<768)){
            demand(!done[j],"already covered by a structural lemma");
            ++analytic;
        }else if(done[j])++removed[r][t];
        else{
            ++left[r][t];
            for(int k=0;k<n;k++)output<<root[k]<<(k+1==n?'\n':' ');
        }
    }
    output.close();demand(bool(output),"remainder write failure");
    cout<<"total="<<list.size()<<" structural="<<analytic<<" excluded="<<cleared<<" remaining="<<list.size()-cleared-analytic
        <<" anchored="<<anchored<<" direct="<<direct<<" alternative="<<changed<<" joint="<<total_joint
        <<" clauses="<<total_clauses<<" matchings="<<total_pairings<<" nodes="<<branch_visits<<"\n";
    for(int r=2;r<d;r++)for(int t=1;t<r;t++)if(left[r][t]||removed[r][t])
        cout<<"r="<<r<<" t="<<t<<" excluded="<<removed[r][t]<<" left="<<left[r][t]<<"\n";
}
