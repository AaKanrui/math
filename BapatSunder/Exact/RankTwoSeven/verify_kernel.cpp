// Exact orbit and polynomial arithmetic for the seven-spinor certificate.
// Build with assertions enabled, e.g.
// g++ -O3 -std=c++17 verify_kernel.cpp -lgmpxx -lgmp -o verify_kernel
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
using U=uint64_t;
using I=int64_t;
using Wide=__int128;
static_assert(sizeof(long)>=8);
using Tuple=array<int,7>;
using Graph=array<int,21>;
constexpr int N=7,D=21,M=6684;
const Tuple Id{0,1,2,3,4,5,6};
static int edge0[D],edge1[D];
static U dotcode[N][N];
// A packed dot monomial uses three bits per edge. All products below have
// vertex degrees at most four and hence no carries can occur.
struct Table {
    static constexpr int Slots=1<<25;
    vector<U> key=vector<U>(Slots);
    vector<unsigned short> val=vector<unsigned short>(Slots);
    vector<Graph> rep;
    vector<Tuple> perms;
    vector<array<U,D>> maps;
    int count=0;
    static int slot(U k){return int((k*0x9e3779b97f4a7c15ULL)>>(64-25));}
    int lookup(U h)const{
        for(int j=slot(h);key[j];j=(j+1)&(Slots-1))
            if(key[j]==h+1)return val[j];
        return -1;
    }
    int operator()(U h)const{
        int a=lookup(h);assert(a>=0);return a;
    }
    void insert(U h,int i){
        for(int j=slot(h);;j=(j+1)&(Slots-1)){
            if(!key[j]){key[j]=h+1;val[j]=i;count++;return;}
            if(key[j]==h+1){assert(val[j]==i);return;}
        }
    }
    static U permute(const Graph& g,const array<U,D>& p){
        U h=0;for(int k=0;k<D;k++)h+=g[k]*p[k];return h;
    }
    template<class F> static void graphs(Tuple cap,F callback){
        Graph g{};
        auto rec=[&](auto& self,int k,U h)->void{
            if(k==D){callback(h,g);return;}
            int i=edge0[k],j=edge1[k],lim=min(cap[i],cap[j]);
            for(int d=0;d<=lim;d++){
                cap[i]-=d;cap[j]-=d;g[k]=d;
                self(self,k+1,h+U(d)*dotcode[i][j]);
                cap[i]+=d;cap[j]+=d;
            }
        };
        rec(rec,0,0);
    }
    Table(){
        int k=0;
        for(int i:Id)for(int j=i+1;j<N;j++,k++){
            edge0[k]=i;edge1[k]=j;dotcode[i][j]=dotcode[j][i]=U(1)<<(3*k);
        }
        Tuple p=Id;
        do{
            perms.push_back(p);array<U,D> pm{};
            for(int j=0;j<D;j++)pm[j]=dotcode[p[edge0[j]]][p[edge1[j]]];
            maps.push_back(pm);
        }while(next_permutation(p.begin(),p.end()));
        Tuple cap;cap.fill(4);
        graphs(cap,[&](U h,const Graph &g){
            if(lookup(h)>=0)return;
            int idx=rep.size();assert(idx<M);
            for(const auto &pm:maps)insert(permute(g,pm),idx);
            rep.push_back(g);
        });
        assert(rep.size()==M&&count==20758650);
        cout<<"Orbit table: "<<rep.size()<<" orbits of "<<count<<" monomials"<<endl;
    }
};
void inc(Z &a,const Z& x,I m){
    if(m>0)mpz_addmul_ui(a.get_mpz_t(),x.get_mpz_t(),(unsigned long)m);
    if(m<0)mpz_submul_ui(a.get_mpz_t(),x.get_mpz_t(),(unsigned long)(-m));
}
Z widen(Wide x){
    if(x<0)return -widen(-x);
    return (Z((unsigned long)(x>>64))<<64)+Z((unsigned long)x);
}

// Compute the real part of a symmetrized product. A term is a real dot
// monomial times either 1 or i times an oriented scalar triple product.
struct Term{U g;int u;I c;};
vector<Term> read_terms(){
    int n;cin>>n;assert(cin&&n>0);
    vector<Term>a(n);
    for(auto& x:a){
        cin>>x.g>>x.u>>x.c;
        assert(cin&&-1<=x.u&&x.u<35&&abs(x.c)<1000000000LL);
    }
    return a;
}
vector<Z> target(const Table& T){
    vector<array<int,3>> triples;
    for(int a:Id)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)
        triples.push_back({a,b,c});
    map<pair<int,int>,vector<pair<U,int>>> shifts;
    for(int i=0;i<35;i++)for(int j=0;j<35;j++){
        auto a=triples[i],b=triples[j];
        do{
            U h=0;int sign=-1; // i^2
            for(int k=0;k<3;k++){
                h+=dotcode[a[k]][b[k]];
                for(int m=0;m<k;m++)if(b[m]>b[k])sign=-sign;
            }
            shifts[{i,j}].push_back({h,sign});
        }while(next_permutation(b.begin(),b.end()));
    }
    vector<Wide> ans(M);
    int n;cin>>n;assert(cin&&n>0&&n<100);
    for(int u=0;u<n;u++){
        I s;cin>>s;assert(cin&&abs(s)<1000000);
        auto A=read_terms(),B=read_terms();
        vector<vector<Term>> x(35),y(35);
        vector<Term> xr,yr;
        for(auto a:A)(a.u<0?xr:x[a.u]).push_back(a);
        for(auto a:B)(a.u<0?yr:y[a.u]).push_back(a);
        for(auto a:xr)for(auto b:yr)ans[T(a.g+b.g)]+=Wide(s)*a.c*b.c;
        for(int i=0;i<35;i++)for(int j=0;j<35;j++){
            auto& sh=shifts[{i,j}];
            for(auto a:x[i])for(auto b:y[j]){
                Wide f=Wide(s)*a.c*b.c;
                for(auto [g,m]:sh)ans[T(a.g+b.g+g)]+=m*f;
            }
        }
    }
    vector<Z> ret;
    for(auto x:ans)ret.push_back(widen(x));
    cout<<"Quartic expanded"<<endl;
    return ret;
}

using Pairing=vector<pair<U,I>>;
struct Feature{U g;int w;};
struct Atoms{
    using Word=vector<int>;
    vector<Word> words;
    map<Word,int> ids;
    vector<vector<Feature>> a;
    vector<vector<Pairing>> inner;
    int id(Word z){
        auto [p,ok]=ids.emplace(z,int(ids.size()));
        if(ok)words.push_back(z);
        return p->second;
    }
    static Pairing contractions(Word u,Word v){
        int l=int(u.size());assert(v.size()==u.size()&&l<=4);
        u.insert(u.end(),v.begin(),v.end());
        map<U,I> ans;
        // Weights for h pairs internal to each side. The normalization is
        // 1, 1, 6, 30, 840 times the STF Frobenius product respectively.
        const I weight[5][3]={{1},{1},{3,-2},{5,-2},{35,-10,8}};
        auto rec=[&](auto& self,int mask,U g,int h)->void{
            if(!mask){ans[g]+=weight[l][h];return;}
            int i=__builtin_ctz(mask);mask^=1<<i;
            for(int j=i+1;j<2*l;j++)if(mask&(1<<j))
                self(self,mask^(1<<j),g+dotcode[u[i]][u[j]],h+(j<l));
        };
        rec(rec,(1<<(2*l))-1,0,0);
        Pairing res;
        for(auto [g,w]:ans)if(w)res.emplace_back(g,w);
        return res;
    }
    Atoms(const Table &T,int l,int t){
        assert(0<=l&&l<=4&&(t==0||t==1||t==2||t==8));
        vector<int> group;
        for(int i=0;i<int(T.perms.size());i++){
            const auto& p=T.perms[i];bool ok=true;
            if(t==8)ok=p[5]==5&&p[6]==6;
            else for(int j=N-t;j<N;j++)ok&=p[j]>=N-t;
            if(ok)group.push_back(i);
        }
        set<pair<U,int>> seen;
        Word w;
        Tuple cap;cap.fill(2);
        auto gen=[&](auto& self,int low)->void{
            if(int(w.size())<l){
                for(int j=low;j<N;j++)if(cap[j]){
                    w.push_back(j);--cap[j];self(self,j);++cap[j];w.pop_back();
                }
                return;
            }
            int q=id(w);
            Table::graphs(cap,[&](U h,const Graph& g){
                if(seen.count({h,q}))return;
                vector<Feature> row;
                for(int j:group){
                    Word w2;
                    for(int k:w)w2.push_back(T.perms[j][k]);
                    sort(w2.begin(),w2.end());
                    int m=id(w2);U b=Table::permute(g,T.maps[j]);
                    if(seen.emplace(b,m).second)row.push_back({b,m});
                }
                assert(!row.empty());a.push_back(move(row));
            });
        };
        gen(gen,0);
        inner.resize(words.size());
        for(size_t i=0;i<words.size();i++)
            for(const auto &v:words)inner[i].push_back(contractions(words[i],v));
    }
};
struct Weight{Z b,c;};
void block(const Table &T,vector<Weight>& ans){
    int l,t,k;cin>>l>>t>>k;assert(cin&&0<k&&k<512);
    Atoms A(T,l,t);
    int n=A.a.size();
    vector<vector<pair<int,I>>> Q(n);
    for(int i=0;i<k;i++){
        int m;cin>>m;assert(cin&&0<m&&m<=n);
        for(int j=0;j<m;j++){
            int b;I x;cin>>b>>x;assert(cin&&0<=b&&b<n&&abs(x)<=100000);
            Q[b].emplace_back(i,x);
        }
    }
    vector<vector<Weight>> H(k,vector<Weight>(k));
    for(int i=0;i<k;i++)for(int j=0;j<=i;j++){
        cin>>H[i][j].b>>H[i][j].c;assert(cin);H[j][i]=H[i][j];
    }
    vector<I> hist(M);vector<int> touched;
    for(int i=0;i<n;i++)if(!Q[i].empty()){
        vector<Weight> row(k);
        for(int a=0;a<k;a++)for(auto [b,q]:Q[i]){
            inc(row[a].b,H[b][a].b,q);
            inc(row[a].c,H[b][a].c,q);
        }
        auto u=A.a[i][0];
        for(int j=0;j<=i;j++)if(!Q[j].empty()){
            Weight w;
            for(auto [a,q]:Q[j]){
                inc(w.b,row[a].b,q);inc(w.c,row[a].c,q);
            }
            if(w.b==0&&w.c==0)continue;
            // Replace the first orbit sum with one representative times
            // its orbit size under the surrounding average over all labels.
            for(auto v:A.a[j])for(auto [g,f]:A.inner[u.w][v.w]){
                int idx=T(u.g+v.g+g);
                if(!hist[idx])touched.push_back(idx);
                hist[idx]+=f;
            }
            I mult=I(A.a[i].size())*(j==i?1:2);
            for(int b:touched){
                I q=mult*hist[b];hist[b]=0;
                if(q){inc(ans[b].b,w.b,q);inc(ans[b].c,w.c,q);}
            }
            touched.clear();
        }
    }
    cout<<"Gram block order "<<l<<", mark "<<t<<": "<<n<<" atoms, "<<k<<" columns"<<endl;
}

// Formal coordinates satisfy d_ij = x_i y_j + y_i x_j + z_i z_j,
// z_i^2 = 1 - 2 x_i y_i.  For real unit vectors (X,Y,Z), take
// x=(X+iY)/sqrt(2), y=conj(x), z=Z.  Every packed code represents the
// average of a monomial over the seven labels: sorting is exact.
U pack(Tuple a){
    sort(a.begin(),a.end());
    U h=0;for(int x:a){assert(0<=x&&x<128);h=128*h+x;}return h;
}
struct Color{
    Tuple d{};
    unordered_map<U,I> raw,red;
    Graph g{};
    static int factorial(int q){return q<2?1:q==2?2:q==3?6:24;}
    void assign(int k,I m){
        while(k<D&&!g[k])k++;
        if(k==D){raw[pack(d)]+=m;return;}
        const int a=edge0[k],b=edge1[k],n=g[k];
        for(int u=0;u<=n;u++)for(int v=0;v<=n-u;v++){
            int w=n-u-v,du=u+5*v+25*w,dv=v+5*u+25*w;
            d[a]+=du;d[b]+=dv;
            assign(k+1,m*(factorial(n)/(factorial(u)*factorial(v)*factorial(w))));
            d[a]-=du;d[b]-=dv;
        }
    }
    void reduce(int i,U h,I m){
        if(i==7){red[pack(d)]+=m;return;}
        int a=h%128,u=a%5,v=a/5%5,w=a/25;
        assert(0<=u+v+w&&u+v+w<=4);
        for(int j=0;j<=w/2;j++){
            d[i]=(u+j)+5*(v+j)+25*(w%2);
            I b=j==0?1:j==1?-2*(w/2):4;
            reduce(i+1,h/128,m*b);
        }
    }
    void expand(const Graph& graph){
        g=graph;d.fill(0);raw.clear();red.clear();
        assign(0,1);
        for(auto [h,m]:raw)reduce(0,h,m);
    }
};
void vanishes(const Table& T,const vector<Z>& residual){
    // At most 14 dots; each expands into three terms; reducing the
    // at most 14 pairs z_i^2 multiplies the coefficient 1-norm by
    // at most 3^14. Thus 3^28 bounds any small integer coefficient.
    Color C;
    unordered_map<U,Z> check;
    int used=0;
    for(int i=0;i<M;i++)if(residual[i]!=0){
        C.expand(T.rep[i]);
        for(auto [h,m]:C.red)if(m)inc(check[h],residual[i],m);
        if(++used%1000==0)cout<<"Reduced "<<used<<" graph coefficients"<<endl;
    }
    for(const auto& v:check)assert(v.second==0);
    cout<<"Identity verified at all "<<check.size()<<" reduced monomials"<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Table T;
    auto lhs=target(T);
    Z den,scale;int n;cin>>den>>scale>>n;
    assert(cin&&den>0&&scale>0&&n>0&&n<50);
    vector<Weight> rhs(M);
    for(int k=0;k<n;k++)block(T,rhs);
    vector<Z> residual(M);
    for(int i=0;i<M;i++)
        residual[i]=lhs[i]*(den*scale)-210*(rhs[i].b*den+rhs[i].c);
    vanishes(T,residual);
    cout<<"PASS: exact seven-spinor quartic identity"<<endl;
}

