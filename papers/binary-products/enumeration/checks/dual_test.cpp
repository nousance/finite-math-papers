// Direct integer checks separate from the finite-field and flat calculations.
#include "dual_flat.hpp"
#include <cstdlib>

namespace dual {
using Integer = std::int64_t;
using Vec = std::array<Integer,r>;

struct Basis {
    std::array<Vec,r> basis{};
    int rank=0;

    void add(int x) {
        Vec row;
        for (int j=0; j<r; ++j) row[j]=sign(x,j);
        for (int j=0; j<r; ++j) if (row[j]) {
            if (!basis[j][j]) {
                basis[j]=row;
                ++rank;
                return;
            }
            Integer d=0, f=row[j];
            for (int i=j; i<r; ++i) {
                row[i] = row[i]*basis[j][j]-f*basis[j][i];
                d=std::gcd(d,row[i]);
            }
            if (d>1) for (auto& value: row) value/=d;
        }
    }
};

Integer determinant(std::array<int,r> labels) {
    std::array<Vec,r> mat;
    for (int i=0; i<r; ++i)
        for (int j=0; j<r; ++j) mat[i][j]=sign(labels[i],j);
    Integer previous=1, parity=1;
    for (int j=0; j<r-1; ++j) {
        int i=j;
        while (i<r && !mat[i][j]) ++i;
        if (i==r) return 0;
        if (i!=j) { parity=-parity; std::swap(mat[i],mat[j]); }
        for (i=j+1; i<r; ++i) for (int k=j+1; k<r; ++k) {
            Integer v=mat[j][j]*mat[i][k]-mat[i][j]*mat[j][k];
            assert(v%previous==0);
            mat[i][k]=v/previous;
        }
        previous=mat[j][j];
    }
    return parity*mat[r-1][r-1];
}

void checkBasis(Mask mask) {
    Tests tests;
    bool good=tests.init(mask);
    std::array<int,r> labels;
    for (auto& v:labels) v=take(mask);
    Integer den=std::abs(determinant(labels));
    assert(good==(den>0));
    if (!good) return;
    for (int x=0;x<n;++x) {
        Vec coeff;
        for (int j=0; j<r; ++j) {
            auto copy=labels;
            copy[j]=x;
            coeff[j]=determinant(copy);
            assert(bool(tests.exchange[x]&bit(labels[j]))==bool(coeff[j]));
        }
        for (int y=0;y<n;++y) {
            Integer v=0;
            for (int i=0;i<r;++i) v+=sign(y,i)*coeff[i];
            assert(bool(tests.valid[x]&bit(y))==(std::abs(v)==den));
        }
    }
}

#if RANK <= 5
void checkSmall(const Cube& cube, const FlatAtlas& atlas) {
    using List=std::array<unsigned,n+1>;
    std::map<Mask,int> counts;
    std::vector<List> zeta(all+1);
    for (Mask p=1;p<=all;++p) {
        ++counts[cube.canonical(p).first];
        Basis basis;
        for (Mask m=p;m;) basis.add(take(m));
        assert(dimension(p)==basis.rank);
        zeta[p][std::popcount(p)]=unsigned(basis.rank==r);
        if (std::popcount(p)==r) checkBasis(p);
    }
    for (auto [p,w]:counts) assert(cube.canonical(p).second==w);
    for (int i=0;i<n;++i) for (Mask p=1;p<=all;++p) if (p&bit(i))
        for (int j=r;j<=n;++j) zeta[p][j]+=zeta[p^bit(i)][j];
    for (Mask p=1;p<=all;++p) if (zeta[p][r]) {
        auto actual=atlas.counts(p);
        for (int j=r;j<=std::popcount(p);++j) assert(actual[j-r]==zeta[p][j]);
    }
}

#else
// Deterministic fixtures through size 14. Enumerate all their subsets.
void checkLarge(const FlatAtlas& atlas) {
    unsigned state=1234567;
    for (int k=r;k<=14;++k) for (int repeat=0; repeat<4; ++repeat) {
        std::array<int,n> points;
        std::iota(points.begin(),points.end(),0);
        Mask set=0,basis=0;
        Basis base;
        for (int i=0;i<n;++i) {
            state=state*1664525u+1013904223u;
            int j=i+state%(n-i);
            std::swap(points[i],points[j]);
            int old=base.rank;
            base.add(points[i]);
            if (base.rank>old) basis |= bit(points[i]);
        }
        checkBasis(basis);
        set=basis;
        for (int x:points) if (std::popcount(set)<k) set |= bit(x);
        std::vector<Mask> direct(k-r+1);
        for (Mask p=set;p;p=(p-1)&set) if (std::popcount(p)>=r) {
            Basis b;
            for (Mask m=p;m;) b.add(take(m));
            if (b.rank==r) ++direct[std::popcount(p)-r];
        }
        assert(direct==atlas.counts(set));
        if (!repeat) atlas.orbit(set);
    }
}
#endif
}

int main() {
    using namespace dual;
    Cube cube;
    FlatAtlas atlas(cube);
#if RANK <= 5
    checkSmall(cube, atlas);
#else
    checkLarge(atlas);
#endif
    std::cout<<"rank "<<r<<" integer subset and determinant checks passed\n";
}
