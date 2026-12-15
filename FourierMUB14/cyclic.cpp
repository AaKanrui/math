// Certify ranks of the ordinary Fourier arrangement and its balanced flats.
// Build: g++ -O3 -std=c++17 cyclic.cpp -o cyclic && ./cyclic
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <map>
#include <utility>
using namespace std;
using I = int64_t;
template<int n,I q,I w> void certify(){
    const int full=(1<<n)-1;
    auto rot=[](int x){return ((x<<1)&full)|(x>>(n-1));};
    auto mul=[](int x,int k){
        int y=0;
        for(int i=0;i<n;++i) if(x>>i&1) y |= 1<<((i*k)%n);
        return y;
    };
    auto wt=[](int x){return __builtin_popcount(x);};
    for(I d=2;d*d<=q;d++) assert(q%d);
    I root[n]; root[0]=1;
    for(int i=1;i<n;++i){root[i]=root[i-1]*w%q;assert(root[i]!=1);}
    assert(root[n-1]*w%q==1);
    I bound=2;
    for(int i=0;i<n/2;i++)bound*=n;
    assert(q>bound);
    vector<int> rep,sz,id(1<<n,-1);
    for(int i=0;i<=full;++i) if(id[i]<0){
        int j=i,h=0; do{ id[j]=int(rep.size()); ++h; j=rot(j); }while(j!=i);
        rep.push_back(i);sz.push_back(h);
    }
    int m=rep.size();
    vector<vector<unsigned char>> R(m,vector<unsigned char>(m));
    for(int x=0;x<m;++x) for(int y=0;y<m;++y){
        // Add frequency rows indexed by B, modulo coordinate rows indexed by A.
        int A=rep[x],B=rep[y],a=wt(A),b=wt(B);
        int M[n][n],i=0;
        for(int u=0;u<n;++u) if(B>>u&1){
            int j=0;
            for(int v=0;v<n;++v) if(!(A>>v&1)) M[i][j++]=root[u*v%n];
            ++i;
        }
        int r=0;
        for(int j=0;j<n-a&&r<b;++j){
            int h=r;
            while(h<b&&!M[h][j]) ++h;
            if(h==b)continue;
            if(h!=r)for(int k=j;k<n-a;++k) swap(M[r][k],M[h][k]);
            for(int t=r+1;t<b;++t) if(M[t][j]){
                for(int k=j+1;k<n-a;++k)
                    M[t][k]=(I(M[t][k])*M[r][j]-I(M[r][k])*M[t][j])%q;
            }
            ++r;
        }
        R[x][y]=a+r;
    }
    for(int x=0;x<m;x++)for(int y=0;y<m;y++)
        for(int k=1;k<n;k++)if(gcd(k,n)==1)
            R[x][y]=max(R[x][y],R[x][id[mul(rep[y],k)]]);
    auto rank=[&](int x,int y){return int(R[id[x]][id[y]]);};
    I euler=0,classes=0,possible=0,dense=0;
    map<pair<int,int>,I> counts;
    for(int x=0;x<m;++x) for(int y=0;y<m;++y){
        int A=rep[x],B=rep[y],r=rank(A,B),a=wt(A),b=wt(B);
        assert(r==rank(B,A));
        assert(r==a+b-n+rank(full^A,full^B));
        I number=sz[x]*sz[y];
        euler+=((a+b)%2?-1:1)*(n-r)*number;
        if(a!=b || a==0 || r==n || r==a+b)continue;
        bool valid=true;
        for(int j=1;j<=full;j<<=1){
            if(rank(A^j,B)!=r+!(A&j) || rank(A,B^j)!=r+!(B&j)){ valid=false;break; }
        }
        if(!valid) continue;
        ++classes; possible+=number;
        auto rk=[&](int s){return rank(s&full,s>>n);};
        int S=A|(B<<n),base=0;
        for(int bit=1;bit<=S;bit<<=1)if((S&bit)&&rk(bit|base)>rk(base))base|=bit;
        assert(wt(base)==r);
        int adj[2*n]={};
        for(int i=0;i<2*n;++i)if((S^base)>>i&1)for(int j=0;j<2*n;++j)if(base>>j&1)
            if(rk(base^(1<<i)^(1<<j))==r){adj[i]|=1<<j;adj[j]|=1<<i;}
        int reach=S&-S;
        for(int k=0;k<2*n;++k)for(int j=0;j<2*n;++j)if(reach>>j&1)reach|=adj[j];
        if(reach!=S)continue;
        if(dense==0) cout<<"first dense "<<A<<" "<<B<<" r="<<r<<"\n";
        dense+=number;counts[{a,r}]+=number;
    }
    cout<<"n="<<n<<" necklaces="<<m<<" chi="<<euler<<" possible orbits="<<classes
        <<" elements="<<possible<<" balanced dense="<<dense<<endl;
    for(auto [k,v]:counts)cout<<"t="<<k.first<<" r="<<k.second<<" count="<<v<<endl;
}
int main(){
    certify<6,1000000009,115381399>();
    certify<10,1000000021,409879727>();
    certify<14,1000000009,559640865>();
}
