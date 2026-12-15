// Independent nonmodular check: every support pair, no quotient by symmetry.
// g++ -O3 -std=c++17 -Wall -Wextra cyclic_exact.cpp -o cyclic_exact && ./cyclic_exact
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Poly = array<int16_t,7>;
constexpr int n = 14, N = 1<<n, full=N-1;
static unsigned char rk[N][N];
static vector<int> masks[n+1];
static int ix[N];
static inline int bit(int z){return __builtin_ctz(z);}
int main(){
    for(int s=0;s<N;s++){
        int k=__builtin_popcount(s); ix[s]=masks[k].size(); masks[k].push_back(s);
    }
    // zeta14 = -omega7^4. Work in Z[T]/(T^7-1) throughout.
    // At most 7! terms of magnitude 1 in any coefficient or partial sum.
    vector<Poly> prev(1);
    prev[0][0]=1;
    for(int k=1;k<=7;k++){
        const int m=masks[k].size(), l=masks[k-1].size();
        vector<Poly> next(k==7?0:m*m);
        for(int S:masks[k]){
            int r=bit(S);
            const Poly* row=&prev[ix[S^(1<<r)]*l];
            for(int T:masks[k]){
                int alt=1;
                Poly v{};
                for(int f=T;f;f&=f-1){
                    int j=bit(f),h=4*r*j%7, sign=(r&j&1)?-alt:alt;
                    const Poly &u=row[ix[T^(1<<j)]];
                    for(int i=0;i<7;i++) v[(i+h)%7]+=sign*u[i];
                    alt=-alt;
                }
                if(k<7) next[ix[S]*m+ix[T]]=v;
                bool nz=false;
                for(int i=1;i<7;i++) nz |= v[i]!=v[0];
                if(nz){
                    rk[S][T]=k;
                    // Jacobi complementary minors; inverse Fourier is scaled conjugate.
                    rk[full^S][full^T]=n-k;
                }
            }
        }
        prev.swap(next);
    }
    rk[full][full]=n;
    int64_t chi=0, balanced=0;
    int64_t byRow[n+1]={}, deficient[n+1]={};
    // Grow all rectangles. Non-full squares or nonsquare matrices
    // attain their rank after deleting a redundant row or column.
    for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){
        for(int S:masks[i])for(int T:masks[j]){
            int r=rk[S][T];
            if(!r&&i&&j){
                int target=min(i,j)-(i==j);
                if(i>j){
                    for(int f=S;f&&r<target;f&=f-1)
                        r=max(r,int(rk[S^(f&-f)][T]));
                }else{
                    for(int f=T;f&&r<target;f&=f-1)
                        r=max(r,int(rk[S][T^(f&-f)]));
                }
                assert(r<=target);
                rk[S][T]=r;
            }
            if(i==j&&r<i) deficient[i]++;
            byRow[i]+=((i+j)%2?-1:1)*(j-r);
        }
    }
    for(int i=0;i<=n;i++){
        chi+=byRow[i];
        cout<<i<<" singular="<<deficient[i]<<" euler="<<byRow[i]<<"\n";
        for(int S:masks[i])for(int T:masks[n-i]){
            int r=rk[S][T];
            if(r>=min(i,n-i))continue;
            bool ok=true;
            for(int a=1;a<N;a<<=1){
                if(rk[S^a][T]!=r+!(S&a)||rk[S][T^a]!=r+!(T&a)){ok=false;break;}
            }
            balanced+=ok;
        }
    }
    cout<<"chi="<<chi<<" potential balanced="<<balanced<<"\n";
    assert(!balanced&&chi==-8464344);
}
