// Exact check for the private point in the (2,3,4) proof.
// C++17. All arithmetic uses signed integers. No files are read.
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
using Word = array<int,7>;
using Matrix = array<Word,7>;
using Form = array<int,4>; // coefficients in alpha, beta, gamma, eta
constexpr int n=24;
Word v[n];
int det(const Matrix& b, int rows=127, int col=0) {
    if (!rows) return 1;
    int sign=1,sum=0;
    for(int i=0;i<7;i++) if(rows&(1<<i)){
        if (b[i][col]) sum += sign*det(b,rows^(1<<i),col+1);
        sign = -sign;
    }
    return sum;
}
long long bases,candidates,possible;
void check(Word C) {
    Matrix B;
    int member[n]={};
    for (int j=0;j<7;j++) {
        B[j]=v[C[j]];
        member[C[j]]=1;
    }
    int den=det(B);
    if (!den) return;
    ++bases;
    int sign=den>0?1:-1;
    den=abs(den);
    for(int h=0;h<3;h++){
        // h indexes the negative coefficient. The other two are cyclic.
        Form g[n]; // minimum of the first two affine pieces
        for(int t=0;t<n;t++){
            int labels[3]={v[t][1],v[t][3],v[t][6]};
            int d=labels[h], e=labels[(h+1)%3], f=labels[(h+2)%3];
            if(2*(e+f)<3*d) g[t]={f-d,e-d,e+f-d,0};
            else g[t]={0,0,0,0};
        }
        // For each private point, interpolate the unique third piece.
        for(int priv=0;priv<7;priv++){
            bool ok=true;
            for(int side:{1,-1}) {
                int X=0,Y=0,Z=0;
                for(int j=0;j<7;j++) if(j!=priv) {
                    int t=C[j], r[3]={v[t][1],v[t][3],v[t][6]};
                    int k=2*(r[(h+1)%3]+r[(h+2)%3])-3*r[h];
                    if (side*k<=0) {
                        X|=1<<(t%2);
                        Y|=1<<((t/2)%3);
                        Z|=1<<(t/6);
                    }
                }
                if (X==3||Y==7||Z==15)ok=false;
            }
            if(!ok)continue;
            ++candidates;
            bool excluded=false;
            for(int t=0;t<n;t++) if (!member[t]){
                Word weights{};
                for(int j=0;j<7;j++){
                    Matrix D=B;
                    D[j]=v[t];
                    weights[j]=det(D)*sign;
                }
                Form diff{};
                for(int k=0;k<3;k++){
                    diff[k]=-den*g[t][k];
                    for(int j=0;j<7;j++) diff[k]+=weights[j]*g[C[j]][k];
                }
                diff[3]=-weights[priv];
                if (*max_element(diff.begin(),diff.end())<=0){
                    excluded=true;
                    break;
                }
            }
            if (!excluded) {
                if(!possible) {
                    cout<<"first survivor "<<h<<" private "<<C[priv];
                    for(int i:C)cout<<" "<<i;
                    cout<<endl;
                }
                ++possible;
            }
        }
    }
}
void choose(Word& C,int pos,int start) {
    if(pos==7){check(C);return;}
    for(int t=start;t+7-pos<=n;t++){
        C[pos]=t;
        choose(C,pos+1,t+1);
    }
}
int main(){
    for(int i=0;i<n;i++){
        int x=i%2,y=(i/2)%3,z=i/6;
        v[i]={1,x,y==1,y==2,z==1,z==2,z==3};
    }
    Word C{};
    choose(C,0,0);
    cout<<"bases "<<bases<<" candidates "<<candidates<<" survivors "<<possible<<endl;
    return possible?1:0;
}
