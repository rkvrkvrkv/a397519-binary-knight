// Optional proof record: a list of forbidden simultaneous switches.
// Pairing numbering is deliberately private to this decoder; no pairing
// index or propagation decision is trusted from the generator.
#include <bitset>
#include <map>
using Options=std::bitset<120>;
uint64_t total_joint=0, total_clauses=0, arity[9]{}, branch_visits=0, total_pairings=0, total_variables=0;
uint64_t conditional_witnesses=0, conditional_exits=0, double_witnesses=0, wide_witnesses=0, projections=0;
struct MatchingDomain{
    // Each possible matching is a list of two-bit row masks.
    vector<vector<mask_t>> matchings;
    mask_t exclusive=0;
    MatchingDomain(const Mat& a,mask_t pair){
        const mask_t L=low(pair), R=pair^L;
        vector<mask_t> x,y;
        for(int i=n-1;i>=0;--i){
            if((a[i]&pair)==L)x.push_back(bit(i));
            if((a[i]&pair)==R)y.push_back(bit(i));
        }
        demand(x.size()==y.size()&&x.size()>=2,"degenerate pair");
        for(auto b:x)exclusive|=b;
        for(auto b:y)exclusive|=b;
        // Match the first remaining left row with any remaining right row.
        vector<mask_t> selected;
        function<void(size_t)> list=[&](size_t k){
            if(k==x.size()){matchings.push_back(selected);return;}
            for(size_t j=k;j<y.size();++j){
                swap(y[k],y[j]);
                selected.push_back(x[k]|y[k]);
                list(k+1);
                selected.pop_back();
                swap(y[k],y[j]);
            }
        };
        list(0);
        size_t f=1;
        for(size_t j=1;j<=x.size();++j)f*=j;
        demand(matchings.size()==f&&f<=120,"incomplete pairing enumeration");
        total_pairings+=f; ++total_variables;
    }
    Options realizes(mask_t rows) const {
        demand(rows&&rows!=exclusive&&!(rows&~exclusive),"invalid row set");
        Options out;
        for(size_t i=0;i<matchings.size();++i){
            bool ok=true;
            for(mask_t b:matchings[i])
                if((b&rows)!=0&&(b&rows)!=b){ok=false;break;}
            if(ok)out.set(i);
        }
        demand(out.any(),"empty matching event");
        return out;
    }
};
struct Forbidden {
    int index;
    Options covered;
};
using Constraint=vector<Forbidden>;
struct Simultaneous{
    map<mask_t,int> ids;
    vector<MatchingDomain> domains;
    vector<Constraint> bans;
    uint64_t tries=0;
    // For every value of one pairing, collect the union of forbidden
    // values at each neighbor. This test is stronger than simple units.
    map<pair<int,int>,vector<Options>> by_pair;
    void prepare(){
        for(auto& c:bans)if(c.size()==2)for(int turn=0;turn<2;++turn){
            auto& x=c[turn];auto& y=c[1-turn];
            auto& table=by_pair[{x.index,y.index}];
            table.resize(domains[x.index].matchings.size());
            for(size_t i=0;i<table.size();++i)
                if(x.covered.test(i))table[i]|=y.covered;
        }
    }
    bool unsat(vector<Options> current){
        ++branch_visits;
        demand(++tries<=1000000,"joint proof too expensive");
        int selected=-1, shortest=1000;
        Options split;
        for(bool changed=true;changed;){
            changed=false;
            shortest=1000;selected=-1;
            for(auto& item:by_pair){
                const auto [v,w]=item.first;
                auto& table=item.second;
                for(size_t p=0;p<table.size();++p){
                    if(current[v].test(p)&&(current[w]&~table[p]).none()){
                        current[v].reset(p);
                        changed=true;
                        if(current[v].none())return true;
                    }
                }
            }
            for(auto& c:bans){
                bool irrelevant=false;
                int optional=0;
                const Forbidden* choice=nullptr;
                size_t smallest=121;
                for(auto& p:c){
                    auto& now=current[p.index];
                    if((now&p.covered).none()){irrelevant=true;break;}
                    if((now&~p.covered).any()){
                        ++optional;
                        if(now.count()<smallest){choice=&p;smallest=now.count();}
                    }
                }
                if(irrelevant)continue;
                if(optional==0)return true;
                if(optional==1){
                    current[choice->index]&=~choice->covered;
                    changed=true;
                }else if(optional<shortest){
                    shortest=optional;
                    selected=choice->index;
                    split=choice->covered;
                }
            }
        }
        if(selected<0)return false; // every constraint is inactive
        // Prefer a variable incident on many still-active bans.
        vector<unsigned> weights(current.size());
        for(auto& c:bans){
            bool active=true;
            for(auto& x:c)if((current[x.index]&x.covered).none()){active=false;break;}
            if(active)for(auto& x:c){
                auto& domain=current[x.index];
                auto overlap=(domain&x.covered).count();
                if(overlap<domain.count())weights[x.index]+=unsigned(2048*overlap/domain.count());
            }
        }
        size_t best=0;
        for(size_t i=0;i<weights.size();++i)if(weights[i]/current[i].count()>best){
            best=weights[i]/current[i].count();selected=int(i);
            split.reset();
            for(size_t j=0;j<120;++j)if(current[i][j]){split.set(j);break;}
        }
        auto other=current;
        current[selected]&=split;
        other[selected]&=~split;
        return unsat(move(current)) && unsat(move(other));
    }
    // A bit of cause[i] names a branch decision used to justify the current
    // restriction on variable i. If the eventual contradiction did not use
    // the most recent decision, omit its remaining sibling branches.
    using Causes=vector<Options>;
    Options contradiction;
    uint64_t activity[120]{};
    // At a fixed point, any longer clause whose other coordinates are
    // forced supplies an additional binary prohibition. Combine such
    // prohibitions for a particular ordered pair before checking support.
    bool tighten(vector<Options>& left,Causes& cause,bool& changed){
        struct Temporary { vector<Options> blocked; Options reasons; };
        map<pair<int,int>,Temporary> added;
        for(const auto& clause:bans){
            if(clause.size()<3)continue;
            const Forbidden* first=nullptr;
            const Forbidden* second=nullptr;
            Options reasons;
            bool skip=false;
            for(const auto& term:clause){
                const auto& d=left[term.index];
                if((d&term.covered).none()){skip=true;break;}
                if((d&~term.covered).none())reasons|=cause[term.index];
                else if(!first)first=&term;
                else if(!second)second=&term;
                else{skip=true;break;}
            }
            if(skip||!second)continue;
            for(int direction=0;direction<2;++direction){
                auto key=make_pair(first->index,second->index);
                auto& item=added[key];
                if(item.blocked.empty()){
                    auto base=by_pair.find(key);
                    if(base!=by_pair.end())item.blocked=base->second;
                    else item.blocked.resize(domains[first->index].matchings.size());
                }
                item.reasons|=reasons;
                for(size_t h=0;h<item.blocked.size();++h)
                    if(first->covered[h])item.blocked[h]|=second->covered;
                swap(first,second);
            }
        }
        for(const auto& item:added){
            const auto [v,w]=item.first;
            auto& current=left[v];
            const auto& table=item.second.blocked;
            for(size_t h=0;h<table.size();++h){
                if(!current[h]||(left[w]&~table[h]).any())continue;
                current.reset(h);
                changed=true;
                cause[v]|=cause[w]|item.second.reasons;
                if(current.none()){
                    contradiction=cause[v];
                    ++activity[v];
                    return true;
                }
            }
        }
        return false;
    }

    bool by_conflict(vector<Options> left, Causes cause){
        ++branch_visits;
        demand(++tries<=1000000,"joint proof too expensive");
        size_t t=left.size();
        demand(t<=120&&cause.size()==t,"invalid support vectors");
        vector<uint64_t> weight(t);
        for(bool any=true;any;){
            any=false;
            for(const auto& item:by_pair){
                const auto [v,w]=item.first;
                const auto& table=item.second;
                for(size_t p=0;p<table.size();++p){
                    if(!left[v].test(p)||(left[w]&~table[p]).any())continue;
                    left[v].reset(p);
                    cause[v]|=cause[w];
                    if(left[v].none()){
                        contradiction=cause[v];
                        ++activity[v];
                        return true;
                    }
                    any=true;
                }
            }
            fill(weight.begin(),weight.end(),0);
            for(const auto& clause:bans){
                bool free=false;
                size_t partial=0;
                const Forbidden* last=nullptr;
                Options forced;
                for(const auto& p:clause){
                    const auto& now=left[p.index];
                    if((now&p.covered).none()){free=true;break;}
                    if((now&~p.covered).any()){last=&p;++partial;}
                    else forced|=cause[p.index];
                }
                if(free)continue;
                if(!partial){
                    contradiction=forced;
                    for(const auto& p:clause)++activity[p.index];
                    return true;
                }
                if(partial==1){
                    int v=last->index;
                    left[v]&=~last->covered;
                    cause[v]|=forced;
                    any=true;
                    continue;
                }
                if(!any)for(const auto& p:clause){
                    auto& remaining=left[p.index];
                    size_t x=(remaining&p.covered).count();
                    if(x<remaining.count())weight[p.index]+=(partial==2?8192:1024)*x/remaining.count();
                }
            }
            if(!any&&n==12&&d==5&&tighten(left,cause,any))return true;
        }
        int k=-1;uint64_t best=0;
        for(size_t i=0;i<t;++i)if(weight[i]){
            auto score=weight[i]*(64+min<uint64_t>(activity[i],2048))/left[i].count();
            if(score>best){best=score;k=int(i);}
        }
        if(k<0)return false; // no active exclusions left
        Options used=cause[k];
        for(size_t p=0;p<120;++p)if(left[k].test(p)){
            auto child=left;
            auto why=cause;
            child[k].reset();child[k].set(p);
            why[k].reset();why[k].set(k);
            if(!by_conflict(move(child),move(why)))return false;
            if(!contradiction.test(k))return true;
            used|=contradiction;
        }
        contradiction=used;
        contradiction.reset(k);
        return true;
    }

    // The pair is always interpreted in the initial (unsorted after moves)
    // row numbering. If several events constrain it, take their intersection.
    void add(Constraint& out, const Mat& a, int f, int rows){
        demand(f>0&&f<=int(all)&&pop(mask_t(f))==2&&rows>0&&rows<=int(all),"invalid event");
        auto it=ids.find(f);
        if(it==ids.end()){
            int pos=int(domains.size());
            domains.emplace_back(a,f);
            it=ids.emplace(f,pos).first;
        }
        int j=it->second;
        auto support=domains[j].realizes(rows);
        for(auto& c:out)if(c.index==j){
            c.covered&=support;
            demand(c.covered.any(),"incompatible events");
            return;
        }
        out.push_back({j,support});
    }
    void apply_switch(Mat& b,mask_t f,mask_t rows){
        for(mask_t u=rows;u;u&=u-1)b[first(u)]^=f;
    }
    void partial(istringstream& row,int line_number,const Mat& a,const Target& goal,Constraint& clause){
        int tag,selected;
        demand(bool(row>>tag>>selected)&&tag==1&&selected>0&&selected<=int(all),"invalid partial record");
        Mat changed=a;
        mask_t used=0;
        while(row>>ws&&!row.eof()){
            int pair,move;
            demand(bool(row>>pair>>move)&&pair>0&&move>0&&pair<=int(all)&&move<=int(all)&&pop(pair)==2,
                    "bad partial term");
            demand(!(used&pair),"partial shared column");
            used|=pair;
            add(clause,a,pair,move);
            auto& w=clause.back();
            auto& matchings=domains.at(w.index).matchings;
            Options allowed;
            for(size_t h=0;h<matchings.size();++h){
                bool ok=true;
                for(auto edge:matchings[h])
                    if((edge&selected)==edge&&pop(edge&move)==1){ok=false;break;}
                if(ok)allowed.set(h);
            }
            demand((w.covered&~allowed).none(),"closure");
            w.covered=allowed;
            apply_switch(changed,pair,move);
        }
        demand(used!=0,"empty partial record");
        ++projections;
        demand(goal.some(changed,selected),"bad partial comparison at "+to_string(line_number));
    }
    void conditional(istringstream& row, int line_number, const Mat& a,
                     const Target& goal,const set<Mat>& earlier,Constraint& clause){
        int tag,p,rows,r;
        demand(bool(row>>tag>>p>>rows>>r)&&tag==0,"bad conditional header");
        add(clause,a,p,rows);
        Mat child=a;
        apply_switch(child,p,rows);
        demand(r>0&&r<=int(all)&&pop(mask_t(r))==2&&pop(mask_t(r&p))==1,"bad new pair");
        MatchingDomain fresh(child,r);
        Options covered;
        while(row>>ws&&!row.eof()){
            int moved,q,other;
            demand(bool(row>>moved>>q>>other)&&moved>0&&moved<=int(all),"bad conditional term");
            covered|=fresh.realizes(moved);
            Mat b=child;
            apply_switch(b,r,moved);
            if(q||other){
                demand(!(q&(p|r)),"invalid inherited pair");
                add(clause,a,q,other);
                apply_switch(b,q,other);
            }
            sort(b.begin(),b.begin()+n,greater<mask_t>());
            demand(earlier.count(b)||goal.rises(b)||Symmetry(b).check(),
                   "unproved conditional outcome at "+to_string(line_number));
            ++conditional_exits;
        }
        demand(covered.count()==fresh.matchings.size(),"incomplete conditional cover");
        demand(clause.size()<=3,"too many conditional variables");
        ++conditional_witnesses;
    }
    // One or two disjoint switches, then one new pair having two
    // possible matchings. Up to two inherited switches in each branch.
    void two_switches(istringstream& row,int line_number,const Mat& a,const Target& goal,
                      const set<Mat>& earlier,Constraint& clause){
        int tag,p,t,q,u,r;
        demand(bool(row>>tag>>p>>t>>q>>u>>r)&&(tag==2||tag==4),"invalid double header");
        add(clause,a,p,t);if(q||u)add(clause,a,q,u);
        demand(!(p&q),"initial double switch has overlapping pairs");
        demand(r>0&&r<=int(all)&&pop(mask_t(r))==2&&r!=p&&r!=q&&bool(r&(p|q)),"invalid new pair");
        Mat child=a;
        apply_switch(child,p,t);
        if(q)apply_switch(child,q,u);
        MatchingDomain local(child,r);
        demand(local.matchings.size()==2,"expected two fresh matchings");
        Options covered;
        for(int j=0;j<2;++j){
            int moved;
            demand(bool(row>>moved)&&moved>0&&moved<=int(all),"invalid double branch");
            covered|=local.realizes(moved);
            Mat b=child;
            apply_switch(b,r,moved);
            int frozen=p|q|r;
            for(int step=0;step<tag/2;++step){
                int s,v;
                demand(bool(row>>s>>v),"missing inherited pair");
                if(!s&&!v)continue;
                demand(!(s&frozen),"invalid final inherited pair");
                add(clause,a,s,v);
                apply_switch(b,s,v);
                frozen|=s;
            }
            sort(b.begin(),b.begin()+n,greater<mask_t>());
            demand(earlier.count(b)||goal.rises(b)||Symmetry(b).check(),
                   "unproved double switch at "+to_string(line_number));
        }
        row>>ws;
        demand(row.eof()&&covered.count()==2,"bad double branch table");
        if(tag==2)++double_witnesses;else ++wide_witnesses;
    }

    void verify(istream& input, int& line_number, int count,
                const Mat& a, const Target& goal, const set<Mat>& earlier){
        string line;
        for(int h=0;h<count;++h){
            demand(bool(getline(input,line)),"missing joint witness");
            ++line_number;
            istringstream row(line);
            mask_t used=0;
            Mat b=a;
            Constraint clause;
            row>>ws;
            if(n==12&&d==5&&(line.rfind("2 ",0)==0||line.rfind("4 ",0)==0)){
                two_switches(row,line_number,a,goal,earlier,clause);
                ++arity[clause.size()];
                ++total_clauses;
                bans.push_back(move(clause));
                continue;
            }
            if(row.peek()=='0'||line.rfind("1 ",0)==0){
                if(row.peek()=='0')conditional(row,line_number,a,goal,earlier,clause);
                else partial(row,line_number,a,goal,clause);
                ++arity[clause.size()];
                ++total_clauses;
                bans.push_back(move(clause));
                continue;
            }
            while(row>>ws&&!row.eof()){
                int f,r;
                demand(bool(row>>f>>r)&&f>0&&r>0&&f<=int(all)&&r<=int(all)&&pop(f)==2,
                       "bad joint term");
                demand(!(used&f),"shared column");
                used|=f;
                add(clause,a,f,r);
                apply_switch(b,f,r);
            }
            demand(!clause.empty(),"empty joint witness");
            sort(b.begin(),b.begin()+n,greater<mask_t>());
            demand(earlier.count(b)||goal.rises(b)||Symmetry(b).check(),
                   "unproved joint outcome at "+to_string(line_number));
            ++arity[clause.size()];
            ++total_clauses;
            bans.push_back(move(clause));
        }
        vector<Options> full(domains.size());
        for(size_t j=0;j<full.size();++j)
            for(size_t i=0;i<domains[j].matchings.size();++i)full[j].set(i);
        // Keep one matching from each class with identical membership
        // in every forbidden event involving this column pair.
        if(n==12&&d==5){
            vector<vector<Options>> parts(domains.size());
            for(size_t i=0;i<parts.size();++i)parts[i].push_back(full[i]);
            for(const auto& clause:bans)for(const auto& p:clause){
                auto& cells=parts[p.index];
                if(cells.size()==domains[p.index].matchings.size())continue;
                for(size_t k=cells.size();k>0;){
                    --k;
                    Options in=cells[k]&p.covered,out=cells[k]&~p.covered;
                    if(in.any()&&out.any()){cells[k]=in;cells.push_back(out);}
                }
            }
            for(size_t i=0;i<parts.size();++i){
                full[i].reset();
                for(auto& cell:parts[i]){
                    for(size_t j=0;j<domains[i].matchings.size();++j)if(cell[j]){full[i].set(j);break;}
                }
            }
        }

        prepare();
        bool gone=bans.size()>=300?by_conflict(full,Causes(full.size())):unsat(move(full));
        demand(gone,"joint constraints still allow a pairing assignment at "+to_string(line_number));
        ++total_joint;
    }
};

