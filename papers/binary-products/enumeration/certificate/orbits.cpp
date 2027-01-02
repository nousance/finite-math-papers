// Enumerate all completions at rank R up to signed coordinate permutations, with every one-point extension.
// Output: one line per representative "mask rank" and then lines "x target perm(z -> image)" as the map of points
// that takes the target representative to the completion of (representative + x).
// Points: z in [0,2^(R-1)), bit i set means coordinate i is -1. The last coordinate is +1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <vector>
#ifndef R
#define R 6
#endif
constexpr int N = 1 << (R-1), P = 37;
using W = std::uint64_t;
using Row = std::array<int, R>;
static int md(int x) { x %= P; return x < 0 ? x+P : x; }
static int inv(int x) { for (int i=1;i<P;i++) if (x*i%P==1) return i; return 0; }
static W bit(int i) { return W{1} << i; }

struct Section {   // exact arithmetic modulo 37, see arguments/Next.md
    std::array<Row,N> pts; std::array<W,N> acc{}; W span=0, tests=0; int rank=0;
    explicit Section(W d) {
        for (int x=0;x<N;x++) for (int k=0;k<R;k++) pts[x][k] = (x>>k&1) ? -1 : 1;
        for (int p=0;p<N && rank<R;p++) if (d>>p&1) {
            int j=rank; while (j<R && md(pts[p][j])==0) j++;
            if (j==R) continue;
            int iv=inv(md(pts[p][j])); Row pv=pts[p]; std::swap(pv[rank],pv[j]);
            for (Row& r : pts) { std::swap(r[rank],r[j]); int t=md(r[rank]*iv); for (int k=0;k<R;k++) r[k]=md(r[k]-t*pv[k]); r[rank]=t; }
            rank++;
        }
        if (rank==0) return;
        W all = rank==R ? (N==64? ~W{0} : bit(N)-1) : bit(1<<(rank-1))-1; tests=all;
        for (int p=0;p<N;p++) {
            bool in=true; for (int k=rank;k<R;k++) if (pts[p][k]) in=false;
            if (!in) continue;
            span |= bit(p);
            for (int y=0;y<(1<<(rank-1));y++) { int v=0; for (int k=0;k<rank;k++) v += (y>>k&1) ? -pts[p][k] : pts[p][k]; v=md(v); if (v==1||v==P-1) acc[p]|=bit(y); }
            if (d>>p&1) tests &= acc[p];
        }
    }
    W closure(W fam) const { W r=0; for (int p=0;p<N;p++) if ((span>>p&1) && !(fam & ~acc[p])) r|=bit(p); return r; }
};
static int imagept(int v,int origin,const Row& ord) { v^=origin; int l=0; for (int j=0;j<R-1;j++) l|=(((v>>ord[j])^(v>>ord[R-1]))&1)<<j; return l; }
static W move(W m,int origin,const Row& ord) { W o=0; while (m) { int v=__builtin_ctzll(m); m&=m-1; o|=bit(imagept(v,origin,ord)); } return o; }
struct Key { W key; int origin; Row ord; };
static Key canon(W mask) {
    Key best{~W{0},0,{}}; if (!mask) { Key k{0,0,{}}; std::iota(k.ord.begin(),k.ord.end(),0); return k; }
    int top=-1; std::vector<int> el; auto dist=[&](int a,int b){int u=__builtin_popcount(a^b);return std::min(u,R-u);};
    for (int p=0;p<N;p++) if (mask>>p&1) { int c1=0,c2=0; for (int v=0;v<N;v++) if (mask>>v&1){int d=dist(p,v);c1+=d==1;c2+=d==2;} int s=65*c1+c2; if (s>top){top=s;el.clear();} if (s==top) el.push_back(p); }
    for (int p : el) {
        std::array<W,R> col{}; for (int v=0;v<N;v++) if (mask>>v&1){ int u=p^v; int c=__builtin_popcount(u); if (2*c==R) continue; if (2*c>R){u^=(1<<R)-1;c=R-c;} for (int j=0;j<R;j++) if (u>>j&1) col[j]+= c==1?65*65:c==2?65:1; }
        Row ord; std::iota(ord.begin(),ord.end(),0); std::sort(ord.begin(),ord.end(),[&](int a,int b){return col[a]!=col[b]?col[a]<col[b]:a<b;});
        std::vector<std::pair<int,int>> blocks; for (int i=0;i<R;){int j=i+1;while(j<R&&col[ord[j]]==col[ord[i]])j++;blocks.push_back({i,j});i=j;}
        auto rec=[&](auto&& self,size_t b)->void{ if (b==blocks.size()){ W k=move(mask,p,ord); if (k<best.key) best=Key{k,p,ord}; return; } auto [i,j]=blocks[b]; std::sort(ord.begin()+i,ord.begin()+j); do self(self,b+1); while (std::next_permutation(ord.begin()+i,ord.begin()+j)); };
        rec(rec,0);
    }
    return best;
}
int main() {
    std::vector<std::map<W,int>> layer(N+1); std::vector<W> reps{0}; std::vector<std::vector<std::array<W,2>>> dummy;
    layer[0][0]=0; std::map<W,int> index; std::vector<W> order;
    // first pass: representatives by size
    std::vector<std::map<W,char>> L(N+1); L[0][0]=1;
    for (int s=0;s<=N;s++) for (auto& [d,c] : L[s]) { index[d]=order.size(); order.push_back(d); Section S(d);
        for (int x=0;x<N;x++) if (!(d>>x&1)) { W ch=(S.span>>x&1)?S.closure(S.tests&S.acc[x]):d|bit(x); Key k=canon(ch); L[__builtin_popcountll(ch)][k.key]=1; } }
    for (W d : order) { Section S(d); printf("D %llu %d\n",(unsigned long long)d,S.rank);
        for (int x=0;x<N;x++) if (!(d>>x&1)) { W ch=(S.span>>x&1)?S.closure(S.tests&S.acc[x]):d|bit(x); Key k=canon(ch);
            int im[N],iv[N]; for (int z=0;z<N;z++) im[z]=imagept(z,k.origin,k.ord); for (int z=0;z<N;z++) iv[im[z]]=z;
            printf("%d %d",x,index[k.key]); for (int j=0;j<R-1;j++) printf(" %d",iv[1<<j]); printf(" %d %d\n",iv[0],iv[N-1]); } }
}
