// Adapted from an earlier search program of this project. See arguments/BasicCensus.md.
// Maximal real sign configurations with both projective sides large.
// The output gives representatives and the minus entries of their tests.
// In each 64-bit mask we number points by their first r-1 sign bits.
// The last coordinate is positive.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

#ifdef NDEBUG
#error "The finite check requires assertions"
#endif

#ifndef RANK
#define RANK 7
#endif
using namespace std;
using Mask = uint64_t;
constexpr int r = RANK;
static_assert(r == 6 || r == 7);
constexpr int width = 1 << (r - 1);
constexpr Mask full = ~Mask(0) >> (64 - width);
constexpr int limit = r == 7 ? 14 : 6;
#ifndef MIN_SIDE
#define MIN_SIDE 14
#endif
constexpr int minimum = MIN_SIDE;
using Vec = array<int, r>;
struct Column {
    Mask domain, minus;
};
vector<Column> columns;
vector<Mask> seeds;
constexpr Mask bit(int i) { return Mask(1) << i; }

inline int sign(int v, int j) { return (v >> j) & 1 ? -1 : 1; }
bool spans(Mask points) {
    // Every nonzero sign determinant is 2^(r-1) times a nonzero
    // integer of magnitude at most 14, hence remains nonzero mod 17.
    int basis[r][r] = {};
    int pivots = 0;
    while (points) {
        int v = countr_zero(points);
        points &= points - 1;
        int row[r];
        for (int j = 0; j < r; j++) {
            row[j] = sign(v, j);
        }
        for (int i = 0; i < r; i++) {
            if (row[i]) {
                if (!basis[i][i]) {
                    for (int j = i; j < r; j++) {
                        basis[i][j] = row[j];
                    }
                    if (++pivots == r) {
                        return true;
                    }
                    break;
                }
                int pivot = row[i];
                for (int j = i; j < r; j++) {
                    row[j] = (row[j] * basis[i][i] - pivot * basis[i][j]) % 17;
                }
            }
        }
    }
    return false;
}
Column make_column(const Vec &nums, int den) {
    Column col{};
    for (int v = 0; v < width; v++) {
        int sum = 0;
        for (int j = 0; j < r; j++) {
            sum += sign(v, j) * nums[j];
        }
        if (abs(sum) == den) {
            col.domain |= bit(v);
        }
        if (sum == -den) {
            col.minus |= bit(v);
        }
    }
    return col;
}
// Cramer's rule and Hadamard bound the primitive integer coefficients.
// Only expand signed permutations after checking size and spanning.
void enumerate(Vec &nums, int i, int lower) {
    if (i < r) {
        for (int j = lower; j <= limit; j++) {
            nums[i] = j;
            enumerate(nums, i + 1, j);
        }
        return;
    }
    int divisor = 0;
    for (int x : nums) {
        divisor = gcd(divisor, x);
    }
    if (!divisor) {
        return;
    }
    for (int den = 1; den <= limit; den++) {
        if (gcd(den, divisor) > 1) {
            continue;
        }
        auto low = make_column(nums, den);
        if (popcount(low.domain) < minimum || !spans(low.domain)) {
            continue;
        }
        seeds.push_back(low.domain);
        Vec perm = nums;
        do {
            Vec v = perm;
            // Fix the first nonzero coefficient positive to remove global sign.
            auto expand = [&](auto self, int j, bool orient) -> void {
                if (j == r) {
                    auto col = make_column(v, den);
                    columns.push_back(col);
                    return;
                }
                self(self, j + 1, orient || v[j]);
                if (orient && v[j]) {
                    v[j] = -v[j];
                    self(self, j + 1, true);
                    v[j] = -v[j];
                }
            };
            expand(expand, 0, false);
        } while (next_permutation(perm.begin(), perm.end()));
    }
}

// Canonical key under permutations of r axes and independent flips.
Mask filters[r - 1];
Mask halves[r][r];
void initialize() {
    for (int v = 0; v < width; v++) {
        for (int j = 0; j < r - 1; j++) {
            if (!(v >> j & 1)) {
                filters[j] |= bit(v);
            }
        }
        for (int i = 0; i < r; i++) {
            for (int j = 0; j < r; j++) {
                if (sign(v, i) != sign(v, j)) {
                    halves[i][j] |= bit(v);
                }
            }
        }
    }
}
inline Mask translate(Mask m, int v) {
    for (int j = 0; j < r - 1; j++) {
        int s = 1 << j;
        if (v & s) {
            m = ((m & filters[j]) << s) | ((m >> s) & filters[j]);
        }
    }
    return m;
}
Mask canonical(Mask m) {
    if (m == full) {
        return full;
    }
    Vec order{};
    iota(order.begin(), order.end(), 0);
    array<Vec, r> key{};
    int a = popcount(m);
    for (int i = 0; i < r; i++) {
        for (int j = 0; j < r; j++) {
            int d = popcount(halves[i][j] & m);
            key[i][j] = min(d, a - d);
        }
        sort(key[i].begin(), key[i].end());
    }
    // The multiset of unsigned distances is invariant under all flips.
    // Retain every order in case of a tie, regardless of stabilizers.
    sort(order.begin(), order.end(),
         [&](int i, int j) { return key[i] != key[j] ? key[i] < key[j] : i < j; });
    Mask best = full;
    auto process = [&](auto self, int p) -> void {
        if (p == r) {
            Mask other = 0;
            for (Mask t = m; t; t &= t - 1) {
                int v = countr_zero(t), w = 0;
                for (int i = 0; i < r - 1; i++) {
                    w |= int(sign(v, order[i]) != sign(v, order[r - 1])) << i;
                }
                other |= bit(w);
            }
            // Consider each possible new origin, so the result contains 0.
            for (Mask t = other; t; t &= t - 1) {
                best = min(best, translate(other, countr_zero(t)));
            }
            return;
        }
        int end = p + 1;
        while (end < r && key[order[p]] == key[order[end]]) {
            end++;
        }
        do {
            self(self, end);
        } while (next_permutation(order.begin() + p, order.begin() + end));
    };
    process(process, 0);
    return best;
}
// Work in the original coordinates and use a canonical key only for pruning.
// At every node the domain indices retained by the parent include all forms
// that can stay valid on a child of the prescribed minimum size.
set<Mask> observed;
int hits = 0;
void visit(Mask s, const vector<int>& candidates) {
    if (!spans(s) || !observed.insert(canonical(s)).second) return;
    int a = popcount(s);
    vector<int> local;
    vector<Mask> cuts, tests;
    for (int i : candidates) {
        Mask v = columns[i].domain & s;
        if (v == s) {
            tests.push_back(columns[i].minus & s);
        } else if (popcount(v) >= minimum) {
            cuts.push_back(v);
        } else {
            continue;
        }
        local.push_back(i);
    }
    int b = int(tests.size());
    if (a >= b && b >= minimum) {
        ++hits;
        cout << "candidate " << a << " " << b << " " << a*b << " " << s;
        for (auto minus : tests) cout << " " << minus;
        cout << "\n";
    }
    sort(cuts.begin(),cuts.end());
    cuts.erase(unique(cuts.begin(),cuts.end()),cuts.end());
    for (auto sub : cuts) visit(sub, local);
}

int main() {
    ios::sync_with_stdio(false);
    initialize();
    Vec nums{};
    enumerate(nums, 0, 0);
    int universal = 0;
    for (auto c : columns) if (c.domain == full) ++universal;
    assert(universal == r && minimum > r);
    cout << "rank " << r << " spanning forms " << columns.size() << " shapes "
         << seeds.size() << endl;
    vector<int> all(columns.size());
    iota(all.begin(),all.end(),0);
    observed.insert(full);
    // All nontrivial closed supports lie in a domain. One representative
    // of each shape suffices by signed coordinate symmetries.
    for (auto s : seeds) if (s != full) visit(s, all);
    cout << "total " << observed.size() << " support orbits, " << hits << " large orbits"
         << endl;
}
