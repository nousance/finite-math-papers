#pragma once
#include "dual_cube.hpp"
#include <map>
#include <set>
#include <unordered_set>

namespace dual {
inline int dimension(Mask points) {
    int basis[r][r]{};
    int size=0;
    while (points) {
        int x=take(points);
        int row[r];
        for (int i=0; i<r; ++i) row[i]=sign(x,i);
        for (int i=0; i<r; ++i) if (row[i]) {
            if (!basis[i][i]) {
                std::copy(row,row+r,basis[i]);
                if (++size==r) return r;
                break;
            }
            int t=row[i];
            for (int j=i; j<r; ++j) row[j]=(basis[i][i]*row[j]-t*basis[i][j])%prime;
        }
    }
    return size;
}

struct Flat {
    Mask points;
    std::int64_t coefficient;
};

struct FlatAtlas {
    const Cube& cube;
    std::vector<Flat> flats;
    std::vector<Mask> hyperplanes;
    std::uint64_t binomial[n+1][n+1]{};

    std::set<Mask> normals() const {
        // The maximal minors of r-1 sign rows, divided by 2^(r-2).
        constexpr int bound = r==7 ? 6 : r==6 ? 3 : r==5 ? 2 : 1;
        std::array<int,r> a{};
        std::set<Mask> result;
        auto generate = [&](auto self, int i, int low)->void {
            if (i<r) {
                for (a[i]=low;a[i]<=bound;++a[i]) self(self,i+1,a[i]);
                return;
            }
            int div=0;
            for (int v:a) div=std::gcd(div,v);
            if (div!=1) return;
            Mask h=0;
            for (int x=0;x<n;++x) {
                int z=0;
                for (int j=0;j<r;++j) z+=sign(x,j)*a[j];
                if (!z) h |= bit(x);
            }
            if (std::popcount(h)>=r && dimension(h)==r-1)
                result.insert(cube.canonical(h).first);
        };
        generate(generate,0,0);
        return result;
    }

    std::vector<Mask> orbit(Mask points) const {
        std::array<int,r> axes;
        std::iota(axes.begin(),axes.end(),0);
        std::vector<Mask> images;
        images.reserve(group);
        do {
            Mask other=0;
            for (Mask u=points;u;) {
                int x=take(u),y=0;
                for (int j=0;j<r-1;++j) y |= ((x>>axes[j])&1)<<j;
                if ((x>>axes[r-1])&1) y ^= n-1;
                other |= bit(y);
            }
            for (int t=0;t<n;++t) images.push_back(cube.shift(other,t));
        } while (std::next_permutation(axes.begin(),axes.end()));
        std::sort(images.begin(),images.end());
        images.erase(std::unique(images.begin(),images.end()),images.end());
        assert(images.size()==std::size_t(cube.canonical(points).second));
        return images;
    }

    explicit FlatAtlas(const Cube& cube):cube(cube) {
        for (int i=0;i<=n;++i) {
            binomial[i][0]=1;
            for (int j=1;j<=i;++j) binomial[i][j]=binomial[i-1][j-1]+binomial[i-1][j];
        }
        flats.push_back({all,1});
        std::set<Mask> seeds=normals();
        for (int rank=r-1; !seeds.empty(); --rank) {
            assert(rank>=r-3);
            std::size_t earlier=flats.size();
            for (Mask h:seeds) {
                std::int64_t mu=0;
                for (std::size_t i=0;i<earlier;++i)
                    if (!(h & ~flats[i].points)) mu-=flats[i].coefficient;
                for (Mask x:orbit(h)) {
                    flats.push_back({x,mu});
                    if (rank==r-1) hyperplanes.push_back(x);
                }
            }
            assert(flats.size()<=230000);
            std::cerr<<"rank "<<rank<<" flat orbits "<<seeds.size()<<" total "<<flats.size()-earlier<<'\n';
            std::set<Mask> next;
            for (Mask h:seeds) {
                std::unordered_set<Mask> seen;
                for (Mask k:hyperplanes) {
                    Mask x=h&k;
                    if (x==h || std::popcount(x)<r || !seen.insert(x).second) continue;
                    if (dimension(x)==rank-1) next.insert(cube.canonical(x).first);
                }
            }
            seeds.swap(next);
        }
        std::map<int,int> histogram;
        for (auto f:flats) ++histogram[std::popcount(f.points)];
        for (auto [s,c]:histogram) std::cerr<<s<<":"<<c<<" ";
        std::cerr<<"\n";
    }

    std::vector<Mask> counts(Mask q) const {
        int size=std::popcount(q);
        std::int64_t weights[n+1]{};
        for (auto f:flats) {
            int j=std::popcount(q&f.points);
            if (j>=r) weights[j]+=f.coefficient;
        }
        std::vector<Mask> result;
        for (int k=r; k<=size; ++k) {
            __int128_t value=0;
            for (int j=k;j<=size;++j) value+=__int128_t(weights[j])*binomial[j][k];
            assert(value>0 && value<=binomial[size][k]);
            result.push_back(Mask(value));
        }
        return result;
    }
};
}
