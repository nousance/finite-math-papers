#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Marked-basis checks require assertions"
#endif
#ifndef RANK
#define RANK 7
#endif

namespace dual {

using Mask = std::uint64_t;
constexpr int r = RANK;
static_assert(r >= 2 && r <= 7);
constexpr int n = 1 << (r-1);
constexpr Mask all = ~Mask(0) >> (64-n);
constexpr int group = [] {
    int g = n;
    for (int i=2; i<=r; ++i) g *= i;
    return g;
}();
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr int sign(int x, int j) { return 1-2*((x>>j)&1); }
inline int take(Mask& bits) {
    int x = std::countr_zero(bits);
    bits &= bits-1;
    return x;
}

// Sorted projective coordinate distances give a color on each axis.  Try
// every permutation within each color and each origin, recording not only
// the minimum, but also how many transformations attain that minimum.
struct Cube {
    Mask halves[r][r]{}, filters[r-1]{};
    Mask shells[n][2]{};
    Cube() {
        for (int x=0; x<n; ++x) {
            for (int y=0; y<n; ++y) {
                int d=std::popcount(unsigned(x^y));
                int j=std::min(d,r-d);
                if (j==1 || j==2) shells[x][j-1] |= bit(y);
            }
            for (int i=0; i<r-1; ++i)
                if (sign(x,i) == 1) filters[i] |= bit(x);
            for (int i=0; i<r; ++i)
                for (int j=0; j<r; ++j)
                    if (sign(x,i)!=sign(x,j)) halves[i][j] |= bit(x);
        }
    }

    // Among points whose deletion leaves a spanning set, accept an
    // augmentation at every maximizer of an invariant shell score.
    bool chosen(Mask points, Mask removable, int x) const {
        auto score=[&](int v) {
            return 65*std::popcount(points & shells[v][0])+std::popcount(points & shells[v][1]);
        };
        int value=score(x);
        for (Mask t=removable^bit(x);t;) if (score(take(t))>value) return false;
        return true;
    }

    Mask shift(Mask m, int x) const {
        for (int j=0; j<r-1; ++j) {
            int s = 1<<j;
            if (x & s) m = ((m & filters[j]) << s) | ((m>>s) & filters[j]);
        }
        return m;
    }

    std::pair<Mask,int> canonical(Mask points) const {
        if (points == all) return {all,1};
        int a = std::popcount(points);
        std::array<Mask,r> colors{};
        std::array<int,r> order;
        std::iota(order.begin(),order.end(),0);
        for (int j=0; j<r; ++j) {
            std::array<int,r> distances;
            for (int k=0; k<r; ++k) {
                int d = std::popcount(points & halves[j][k]);
                distances[k] = std::min(d, a-d);
            }
            std::sort(distances.begin(),distances.end());
            for (int d: distances) colors[j] = colors[j]*65+d;
        }
        std::sort(order.begin(),order.end(),[&](int u, int v) {
            return colors[u] != colors[v] ? colors[u] < colors[v] : u<v;
        });
        Mask best = all;
        int stabilizer = 0;
        auto visit = [&](auto self, int start) -> void {
            if (start != r) {
                int end = start+1;
                while (end<r && colors[order[start]]==colors[order[end]]) ++end;
                do self(self,end);
                while (std::next_permutation(order.begin()+start,order.begin()+end));
                return;
            }
            Mask image = 0;
            for (Mask t=points; t;) {
                int x=take(t);
                int v=0;
                for (int j=0; j<r-1; ++j) v |= ((x>>order[j])&1)<<j;
                if ((x>>order[r-1])&1) v ^= n-1;
                image |= bit(v);
            }
            for (Mask t=image; t;) {
                Mask candidate = shift(image,take(t));
                if (candidate < best) {best=candidate; stabilizer=1;}
                else if (candidate == best) ++stabilizer;
            }
        };
        visit(visit,0);
        assert(stabilizer>0 && group%stabilizer==0);
        return {best, group/stabilizer};
    }
};

#ifdef DUAL_ALTERNATE
constexpr int prime = 43;
#else
constexpr int prime = 37;
#endif
constexpr int residue(int x) {
    int t=x%prime;
    return t<0 ? t+prime : t;
}

constexpr auto inverse = [] {
    std::array<int,prime> result{};
    for (int i=1; i<prime; ++i) for (int j=1; j<prime; ++j)
        if (residue(i*j)==1) result[i]=j;
    return result;
}();

struct Tests {
    Mask valid[n], exchange[n]{};
    bool init(Mask basis) {
        assert(std::popcount(basis) == r);
        int a[r][2*r]{}, labels[r];
        for (int i=0; i<r; ++i) {
            int v=labels[i]=take(basis);
            for (int j=0; j<r; ++j) a[i][j]=sign(v,j);
            a[i][r+i]=1;
        }
        for (int i=0; i<r; ++i) {
            int j=i;
            while (j<r && !a[j][i]) ++j;
            if (j==r) return false;
            std::swap(a[i],a[j]);
            int f=inverse[residue(a[i][i])];
            for (int k=i; k<2*r; ++k) a[i][k]=residue(f*a[i][k]);
            for (j=0; j<r; ++j) {
                if (i==j) continue;
                f=a[j][i];
                for (int k=i; k<2*r; ++k) a[j][k]=residue(a[j][k]-f*a[i][k]);
            }
        }
        for (int x=0; x<n; ++x) {
            int c[r]{};
            for (int i=0; i<r; ++i)
                for (int j=0; j<r; ++j) c[i] += sign(x,j)*a[j][r+i];
            for (int i=0; i<r; ++i) if (residue(c[i])) exchange[x] |= bit(labels[i]);
            valid[x]=0;
            for (int y=0; y<n; ++y) {
                int z=0;
                for (int i=0; i<r; ++i) z+=c[i]*sign(y,i);
                if (residue(z)==1 || residue(z)==prime-1) valid[x] |= bit(y);
            }
        }
        return true;
    }
};
}
