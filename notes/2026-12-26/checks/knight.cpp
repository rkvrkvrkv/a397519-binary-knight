// Shannon knight A397519, Kirill Romashov's research project, December 2026.
// Exact membership and exhaustion by rank. Sparse part fits three bytes per slot.
// Times are zero-based, N is a number of visited terms.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <cstdio>
using U=std::uint64_t;
using I=std::uint32_t;
using B=std::uint8_t;
#ifndef SLOTS
#define SLOTS 27
#endif
#ifndef LOW
#define LOW 26
#endif
constexpr unsigned hbits=SLOTS+17;      // in-table range [0,2^hbits)
constexpr U cap=9ULL<<SLOTS, range=1ULL<<hbits, dense=1ULL<<LOW;
constexpr unsigned height=58, visitbits=22;
static_assert((range+cap-1)/cap <= (1U<<14));
static_assert(hbits<=height && LOW<hbits && SLOTS<=27);
struct Slot {
    B a,b,c;
    inline unsigned get()const{return unsigned(a)+(unsigned(b)<<8)+(unsigned(c)<<16);}
    inline void set(unsigned y){a=B(y);b=B(y>>8);c=B(y>>16);}
};
static_assert(sizeof(Slot)==3);
static std::vector<B> lo(dense);
static std::vector<Slot> tab(cap);
// Keys for overflow are permuted values < range or original values >= range.
static std::unordered_map<U,B> extra;
static U nt=0,steps=0,overs=0,wide=0;
static unsigned peak=0;
inline U perm(U x){
    // bijection of hbits-bit words
    x^=x>>19; x=(x*0x9e3779b97f4bULL)&(range-1);
    x^=x>>17; return (x*0xbf58476d1ce5ULL)&(range-1);
}
inline B* spill(U v){
    auto pos=extra.find(v);return pos==extra.end()?nullptr:&pos->second;
}
inline void putExtra(U v,B r){
    if(!extra.emplace(v,r).second)throw std::runtime_error("duplicate extra");
    if(v>=range)++wide;else ++overs;
}
inline B* lookup(U y){
    if(y<dense)return &lo[y];
    if(y>=range)return spill(y);
    U v=perm(y),i=v%cap;
    I want=I(v/cap)<<6;
    for(I d=0;d<16;++d){
        Slot& slot=tab[i];
        I e=slot.get();
        if(!e||e>>20<d)return nullptr;
        if((e&~I(63))==want)return &slot.a;
        want+=1u<<20;
        if(++i==cap)i=0;
    }
    return spill(v);
}
inline bool used(U y){B* p=lookup(y);return p&&(*p&63);}
inline void add(U y){
    if(y<dense){if(lo[y])throw std::runtime_error("duplicate low");lo[y]=1;return;}
    if(y>=range){putExtra(y,1);return;}
    U v=perm(y),i=v%cap;
    I a=(I(v/cap)<<6)|1;
    for(;;){
        I old=tab[i].get();
        peak=std::max(peak,a>>20);
        if(!old){tab[i].set(a);++nt;return;}
        if((old>>6)==(a>>6))throw std::runtime_error("duplicate high");
        if((a>>20)>(old>>20)){tab[i].set(a);a=old;}
        if((a>>20)==15){
            U home=(i>=15?i:i+cap)-15;
            putExtra(home+cap*((a>>6)&16383),a&63);
            return;
        }
        a+=1u<<20;
        if(++i==cap)i=0;
    }
}
inline void certify(B* p,unsigned h){*p=B((*p&192)|(h+1));}
U search(U y,unsigned h){
    B* p=lookup(y);
    if(!p||!(*p&63))return y;
    unsigned r=(*p&63)-1;
    if(r>=h)return 0;
    U open=(~y)&((1ULL<<h)-1)&~((1ULL<<r)-1);
    while(open){
        unsigned d=std::countr_zero(open);
        ++steps;
        U z=search(y|(1ULL<<d),d);
        if(z){
            if(r<d)certify(p,d);
            return z;
        }
        open&=open-1;
    }
    certify(p,h); return 0;
}
U take(U attack,U mex){
    if(!mex&&!(attack&1))return 0;
    for(unsigned k=(mex?std::bit_width(mex)-1:0);k<height;k++){
        U top=1ULL<<k;
        U y=search(top|(attack&(top-1)),k);
        if(y)return y;
    }
    throw std::overflow_error("height");
}
U missing(U x){return x?((1ULL<<std::bit_width(x))-1)^x:1;}
int main(int argc,char**argv){
    U stop=(argc>1?std::stoull(argv[1]):1000000),timelimit=(argc>2?std::stoull(argv[2]):0);
    if(stop>=std::numeric_limits<I>::max())throw std::overflow_error("index");
    U near=0,far=0,mex=0,mx=0,series=16;
    std::vector<I> visit(1ULL<<visitbits,std::numeric_limits<I>::max());
    auto start=std::chrono::steady_clock::now();
    auto elapsed=[&](){return std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now()-start).count();};
    std::array<U,64> count{},quart{},half{},q75{},done{};
    constexpr std::array<U,21> masks={3,6,9,18,33,45,7,15,31,63,127,255,645,37,74,164,322,82565,511,1023,2047};
    std::array<U,masks.size()> seen{},freec{},gap{},last{},exact{};
    U sumlen=0,sumfree=0,sumsites=0,full=0;
    // Counts for the two adjacent residues, exact low suffixes, and a moving pair.
    std::array<U,4> record{};
    std::array<U,64> prefixMax{},prefixHits{},prefixLast{},spans{};
    std::array<U,1<<14> lowFree{},lowUsed{};
    for(U t=0;t<stop;t++){
        U forbidden=(near<<2)|(near>>2)|(far<<1)|(far>>1);
        U x=take(forbidden,mex),z=missing(x);
        if(x<mex||(forbidden&z))throw std::logic_error("illegal");
        if(x<visit.size())visit[x]=I(t);
        add(x);while(used(mex))++mex;
        if(x){
            unsigned k=std::bit_width(x)-1;
            U n=++count[k],w=1ULL<<k;
            if(4*n==w)quart[k]=t;
            if(2*n==w)half[k]=t;
            if(4*n==3*w)q75[k]=t;
            if(n==w)done[k]=t;
            sumlen+=k+1;
            sumfree+=std::popcount(~forbidden&(w-1));
            sumsites+=std::popcount(z);
            full+=((~forbidden&(w-1))==z);
            if(x==series){std::cout<<"stripe "<<x<<" "<<t<<'\n';series=8*series+16;}
            if(x==w||x==w+2||x==w+4||z==6||z==2||z==0||z==645||z==164||z==322||z==82565||z==1||z==9||z==18)
              std::cout<<"special "<<t<<" "<<x<<" "<<k<<" "<<z<<'\n';
        }
        for(unsigned i=0;i<masks.size();++i){
            U p=masks[i];seen[i]+=((z&p)==p);exact[i]+=(z==p);
            if(!(p&forbidden)){freec[i]++;gap[i]=std::max(gap[i],t-last[i]);last[i]=t;}
        }
        unsigned zeros=std::countr_zero(forbidden);
        for(unsigned h=1;h<=std::min(zeros,63u);++h){
            prefixMax[h]=std::max(prefixMax[h],t-prefixLast[h]);
            prefixLast[h]=t;++prefixHits[h];
        }
        ++lowFree[(~forbidden)&16383];++lowUsed[z&16383];
        if(z&0x5555555555555555ULL && z&0xaaaaaaaaaaaaaaaaULL){
            unsigned i=std::countr_zero(z);
            U left=z>>i;
            unsigned j=std::countr_zero(left&0xaaaaaaaaaaaaaaaaULL);
            ++spans[j];
        }
        mx=std::max(mx,x);far=near;near=z;
        bool end=t+1==stop;
        if((t+1)%100000==0&&((timelimit&&U(elapsed())>=timelimit)||nt>=cap*825/1000||extra.size()>9000000))end=true;
        if(end||t+1==100000||t+1==1000000||t+1==373300000||(t+1)%5000000==0||std::has_single_bit(t+1)){
            std::cerr<<t+1<<" sec="<<elapsed()<<" mex="<<mex<<" max="<<mx<<" high="<<nt<<" recursive="<<steps<<" peak="<<peak<<" overflow="<<overs<<" wide="<<wide<<std::endl;
            std::cout<<"sum length "<<sumlen<<" free "<<sumfree<<" sites "<<sumsites<<" all "<<full<<'\n';
            for(unsigned i=0;i<masks.size();++i)std::cout<<"mask "<<masks[i]<<" "<<seen[i]<<" "<<freec[i]<<" "<<exact[i]<<" "<<gap[i]<<" "<<last[i]<<'\n';
            std::cout<<"N "<<t+1<<" mex "<<mex<<" max "<<mx<<" actual01 "<<seen[0]<<" free01 "<<freec[0]<<" actual0279 "<<seen[12]<<" free0279 "<<freec[12]<<" actual12 "<<seen[1]<<" free12 "<<freec[1]<<'\n';
            for(unsigned k=0;k<unsigned(std::bit_width(mx));++k)std::cout<<k<<" "<<count[k]<<" "<<quart[k]<<" "<<half[k]<<" "<<q75[k]<<" "<<done[k]<<'\n';
            std::cout.flush();
            if(argc>3&&(end||(t+1)%50000000==0||t+1==373300000)){
                std::string file=argv[3],tmp=file+".tmp";
                std::ofstream out(tmp,std::ios::binary);
                out.write(reinterpret_cast<const char*>(visit.data()),visit.size()*sizeof(I));out.close();
                if(!out||std::rename(tmp.c_str(),file.c_str()))throw std::runtime_error("table");
                std::ofstream summary(file+".counts");
                summary<<"terms "<<(t+1)<<'\n';
                for(int h=1;h<=63;h++)summary<<"prefix "<<h<<" "<<prefixHits[h]<<" "<<prefixMax[h]<<" "<<prefixLast[h]<<" "<<spans[h]<<'\n';
                for(unsigned j=0;j<lowFree.size();j++)summary<<"pattern "<<j<<" "<<lowFree[j]<<" "<<lowUsed[j]<<'\n';
                summary.close();if(!summary)throw std::runtime_error("counts");
            }
            if(end)break;
        }
    }
}
