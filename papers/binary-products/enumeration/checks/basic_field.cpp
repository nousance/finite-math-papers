// The rank-six rectangle bound, Appendix D.3 of the paper on binary products.
// Compile as C++20 with assertions. No input or precomputed catalogues.
// Signed words are represented by their negative coordinates, bit 6 clear.
// A row set is a 64-bit mask indexed by words.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

#ifdef NDEBUG
#error This checker requires assertions
#endif
using namespace std;
using u64 = uint64_t;
using Axis = array<int, 7>;
using Form = Axis;
using Table = vector<u64>;
constexpr u64 bit(int i) {
    assert(i >= 0 && i < 64);
    return u64(1) << i;
}
constexpr u64 low(int n) {
    return n == 64 ? ~u64(0) : bit(n) - 1;
}
int take(u64 &m) {
    assert(m);
    int i = countr_zero(m);
    m &= m - 1;
    return i;
}
constexpr Axis identity_axis{0, 1, 2, 3, 4, 5, 6};
u64 coordinates[7];
Axis words[64];
int inv[17];

// Row-reduce a selection of sign words in F_17. Test membership in a spanning set.
bool spans(u64 X) {
    Axis basis[7]{};
    int used = 0;
    while (X) {
        auto v = words[take(X)];
        for (int j = 0; j < 7; ++j) {
            int c = v[j];
            if (!c)
                continue;
            if (!(used >> j & 1)) {
                used |= 1 << j;
                if (used == 127)
                    return true;
                for (int k = j + 1; k < 7; ++k)
                    basis[j][k] = v[k] * inv[c] % 17;
                break;
            }
            for (int k = j + 1; k < 7; ++k)
                v[k] = (v[k] + (17 - c) * basis[j][k]) % 17;
        }
    }
    return false;
}

struct Evaluation {
    u64 domain, negative;
    Form f;
};
vector<Evaluation> forms;
Evaluation measure(Form f) {
    u64 D = 0, N = 0;
    for (int x = 0; x < 64; ++x) {
        int s = inner_product(words[x].begin(), words[x].end(), f.begin(), 0);
        int r = (s % 17 + 17) % 17;
        if (r == 1 || r == 16)
            D |= bit(x);
        if (r == 16)
            N |= bit(x);
    }
    return {D, N, f};
}
int types = 0, sorted_count = 0;
// Sorted absolute coefficients suffice up to signed permutations.
// Keep different forms separately even when their domains agree.
void generate(Form f = {}, int n = 0) {
    if (n < 7) {
        for (int i = n ? f[n - 1] : 0; i <= 8; ++i) {
            f[n] = i;
            generate(f, n + 1);
        }
        return;
    }
    ++sorted_count;
    u64 D = measure(f).domain;
    if (popcount(D) < 14 || !spans(D))
        return;
    ++types;
    do {
        int support = 0;
        for (int j = 0; j < 7; ++j)
            if (f[j])
                support |= 1 << j;
        // First nonzero entry positive.
        int free_bits = support & (support - 1);
        for (int s = 0;; s = (s - free_bits) & free_bits) {
            Form g = f;
            for (int j = 0; j < 7; ++j)
                if (s >> j & 1)
                    g[j] *= -1;
            forms.push_back(measure(g));
            assert(popcount(forms.back().domain) == popcount(D));
            if (s == free_bits)
                break;
        }
    } while (next_permutation(f.begin(), f.end()));
}

// Arbitrary permutations of the seven axes, renormalizing the final coordinate.
unsigned char action[5040][64];
int permutation_index(const Axis &p) {
    int i = 0, rest = 127;
    for (int j : p) {
        i = i * popcount(unsigned(rest)) + popcount(unsigned(rest & ((1 << j) - 1)));
        rest ^= 1 << j;
    }
    return i;
}
void init() {
    for (int x = 0; x < 64; ++x)
        for (int j = 0; j < 7; ++j) {
            if (x >> j & 1)
                coordinates[j] |= bit(x);
            words[x][j] = (x >> j & 1) ? 16 : 1;
        }

    for (int a = 1; a < 17; ++a)
        for (int b = 1; b < 17; ++b)
            if (a * b % 17 == 1)
                inv[a] = b;
    Axis p = identity_axis;
    int k = 0;
    do {
        assert(permutation_index(p) == k);
        for (int x = 0; x < 64; ++x) {
            int y = 0;
            for (int j = 0; j < 7; ++j)
                y |= ((x >> p[j]) & 1) << j;
            action[k][x] = (y >= 64 ? 127 - y : y);
        }
        ++k;
    } while (next_permutation(p.begin(), p.end()));
    assert(k == 5040);
}

int distance_mod_sign(u64 x, u64 y, u64 X) {
    return min(popcount((x ^ y) & X), popcount(~(x ^ y) & X));
}
// Reversing axes at a word r sends each word x to x XOR r.
// Each bit of r swaps alternate blocks of a power-of-two size.
u64 translate(u64 x, int r) {
    if (r & 1)
        x = ((x & 0x5555555555555555ULL) << 1) | ((x >> 1) & 0x5555555555555555ULL);
    if (r & 2)
        x = ((x & 0x3333333333333333ULL) << 2) | ((x >> 2) & 0x3333333333333333ULL);
    if (r & 4)
        x = ((x & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL);
    if (r & 8)
        x = ((x & 0x00ff00ff00ff00ffULL) << 8) | ((x >> 8) & 0x00ff00ff00ff00ffULL);
    if (r & 16)
        x = ((x & 0x0000ffff0000ffffULL) << 16) | ((x >> 16) & 0x0000ffff0000ffffULL);
    if (r & 32)
        x = rotl(x, 32);
    return x;
}
// Sort the seven axes by distance profile. Try all ties and positive rows.
// Each candidate comes from a signed permutation.
struct Canonical {
    u64 best = ~u64(0);
    u64 X;
    Axis p = identity_axis;
    u64 profiles[7];
    void walk(int first) {
        if (first == 7) {

            auto &map = action[permutation_index(p)];
            u64 m = 0;
            for (u64 s = X; s;)
                m |= bit(map[take(s)]);
            for (u64 s = m; s;)
                best = min(best, translate(m, take(s)));
            return;
        }
        int end = first + 1;
        while (end < 7 && profiles[p[first]] == profiles[p[end]])
            ++end;
        do {
            walk(end);
        } while (next_permutation(p.begin() + first, p.begin() + end));
    }
    u64 key(u64 mask) {
        X = mask;
        for (int i = 0; i < 7; ++i) {
            Axis scores;
            for (int j = 0; j < 7; ++j)
                scores[j] = distance_mod_sign(coordinates[i], coordinates[j], X);
            sort(scores.begin(), scores.end());
            u64 z = 0;
            for (int d : scores)
                z = z * 64 + d;
            profiles[i] = z;
        }
        sort(p.begin(), p.end(), [&](int a, int b) {
            return profiles[a] != profiles[b] ? profiles[a] < profiles[b] : a < b;
        });
        walk(0);
        return best;
    }
};
unordered_set<u64> orbits;
unsigned eligible = 0;
struct Instance {
    u64 X;
    vector<int> cols;
};
vector<Instance> tests;
// Recompute profiles with all columns. A basis maximizing its sorted
// list of profiles passes, since an exchange cannot improve the list.
void exchange(u64 X, const vector<int> &cols) {
    ++eligible;
    array<vector<int>, 7> prof;
    for (int j = 0; j < 7; ++j) {
        for (int k : cols)
            prof[j].push_back(distance_mod_sign(coordinates[j], forms[k].negative, X));
        sort(prof[j].begin(), prof[j].end());
        assert(prof[j][0] == 0 && prof[j][1] != 0);
    }

    for (int k : cols) {
        vector<int> fp;
        for (int l : cols)
            fp.push_back(distance_mod_sign(forms[k].negative, forms[l].negative, X));
        sort(fp.begin(), fp.end());
        assert(fp[0] == 0 && fp[1] != 0);
        for (int j = 0; j < 7; ++j)
            if (forms[k].f[j] != 0) {
                if (prof[j] < fp)
                    return;
            }
    }
    tests.push_back({X, cols});
}

// A column of a child must already meet the parent in at least 14 words.
void visit(u64 X, const vector<int> &candidates) {
    if (!orbits.insert(Canonical{}.key(X)).second)
        return;
    vector<int> usable, cols;
    vector<u64> children;

    for (int i : candidates) {
        u64 Y = X & forms[i].domain;
        if (popcount(Y) < 14)
            continue;
        usable.push_back(i);
        if (X == Y)
            cols.push_back(i);
        else
            children.push_back(Y);
    }
    if (cols.size() >= 14 && int(cols.size()) <= popcount(X))
        exchange(X, cols);
    sort(children.begin(), children.end());
    children.erase(unique(children.begin(), children.end()), children.end());

    for (u64 Y : children)
        if (spans(Y)) {

            visit(Y, usable);
        }
}

// Construct and check explicit partitions of the ones.
struct Rect {
    u64 rows, cols;
    int area() const {
        return popcount(rows) * popcount(cols);
    }
};
using Cover = vector<Rect>;
Table transpose(const Table &A, int w) {
    Table B(w, 0);
    for (int i = 0; i < int(A.size()); ++i)
        for (u64 m = A[i]; m;)
            B[take(m)] |= bit(i);
    return B;
}
void flip(Cover &c) {
    for (auto &r : c)
        swap(r.rows, r.cols);
}
// A repeated use of a covered cell causes an assertion failure.
void verify(const Table &A, const Cover &c) {
    assert(c.size() <= 12);
    Table remaining = A;
    for (const Rect &r : c) {
        assert(r.rows && r.cols);
        assert(!(r.rows & ~low(A.size())));
        for (u64 m = r.rows; m;) {
            u64 &z = remaining[take(m)];
            assert((z & r.cols) == r.cols);
            z ^= r.cols;
        }
    }
    for (u64 t : remaining)
        assert(!t);
}
// A union of two smaller disjoint row supports has already been solved
// on each part. Recover its generator indices by a bitwise union. Each
// generator crossed with the rows that use it is a rectangle.
Cover generate_rows(const Table &A) {
    Table t;
    for (u64 x : A)
        if (x)
            t.push_back(x);
    sort(t.begin(), t.end());
    t.erase(unique(t.begin(), t.end()), t.end());
    Table code(t.size());
    Cover out;
    for (unsigned i = 0; i < t.size(); ++i) {
        for (unsigned j = 0; j < i; ++j) {
            if (t[j] & ~t[i])
                continue;
            u64 complement = t[i] ^ t[j];
            auto k = lower_bound(t.begin(), t.begin() + i, complement);
            if (k != t.begin() + i && *k == complement) {
                code[i] = code[j] | code[k - t.begin()];
                break;
            }
        }
        if (!code[i]) {
            code[i] = bit(int(out.size()));
            out.push_back({0, t[i]});
        }
    }
    for (unsigned i = 0; i < A.size(); ++i)
        if (A[i]) {
            int j = lower_bound(t.begin(), t.end(), A[i]) - t.begin();
            for (u64 m = code[j]; m;)
                out[take(m)].rows |= bit(i);
        }
    return out;
}
Cover generators(const Table &A, int w) {
    Cover row = generate_rows(A);
    Cover col = generate_rows(transpose(A, w));
    flip(col);
    return col.size() < row.size() ? col : row;
}
// Divide columns into agreements and disagreements. Either orientation
// may give the smaller generator bound independently on each side.
Cover split(const Table &A, int w) {
    for (unsigned i = 0; i < A.size(); ++i)
        for (unsigned j = 0; j < i; ++j) {
            u64 diff = A[i] ^ A[j];
            auto yes = A, no = A;
            for (auto &s : yes)
                s &= ~diff;
            for (auto &s : no)
                s &= diff;
            auto c = generators(yes, w);
            auto d = generators(no, w);
            if (c.size() + d.size() <= 12) {
                c.insert(c.end(), d.begin(), d.end());
                return c;
            }
        }
    return {};
}
// Only the 46 residual pivots need a search. Use nonempty row sets
// and every nonempty subset of their common negative columns.
struct Search {
    const Table &A;
    Table left;
    Cover list, result;

    void enumerate(unsigned from, u64 rows, u64 common) {
        for (unsigned i = from; i < A.size(); ++i) {
            u64 next = common & A[i];
            if (!next)
                continue;
            u64 add = rows | bit(i);
            for (u64 cols = next; cols; cols = (cols - 1) & next)
                list.push_back({add, cols});
            enumerate(i + 1, add, next);
        }
    }
    bool search(unsigned start, int remaining) {

        if (!remaining)
            return true;
        for (unsigned i = start; i < list.size(); ++i) {
            auto r = list[i];
            // Everything after this rectangle also has insufficient area.
            if (r.area() * (12 - int(result.size())) < remaining)
                break;
            u64 m = r.rows;
            bool fits = true;
            while (m)
                if ((left[take(m)] & r.cols) != r.cols) {
                    fits = false;
                    break;
                }
            if (!fits)
                continue;
            for (m = r.rows; m;)
                left[take(m)] ^= r.cols;
            result.push_back(r);
            if (search(i + 1, remaining - r.area()))
                return true;
            result.pop_back();
            for (m = r.rows; m;)
                left[take(m)] ^= r.cols;
        }
        return false;
    }
    explicit Search(const Table &a) : A(a), left(a) {
        enumerate(0, 0, ~u64(0));
        stable_sort(list.begin(), list.end(), [](Rect a, Rect b) { return a.area() > b.area(); });
        int count = 0;
        for (u64 x : A)
            count += popcount(x);
        bool ok = search(0, count);
        assert(ok);
    }
};
void solve() {
    unsigned by_generators = 0, by_splits = 0, by_search = 0;
    unsigned verified = 0;
    for (const auto &[X, cols] : tests) {
        Table orig;
        int w = int(cols.size());
        for (u64 s = X; s;) {
            int i = take(s);
            u64 row = 0;
            for (int j = 0; j < w; ++j)
                if (forms[cols[j]].negative & bit(i))
                    row |= bit(j);
            orig.push_back(row);
        }
        // Make the selected row positive, then make column j positive.
        for (u64 pivot : orig)
            for (int j = 0; j < w; ++j) {
                auto A = orig;
                for (auto &x : A) {
                    x ^= pivot;
                    if (x & bit(j))
                        x ^= low(w);
                }
                Cover ans = generators(A, w);
                if (ans.size() <= 12)
                    ++by_generators;
                else {
                    ans = split(A, w);
                    if (ans.empty()) {
                        ans = split(transpose(A, w), A.size());
                        flip(ans);
                    }
                    if (!ans.empty())
                        ++by_splits;
                    else {
                        ++by_search;
                        Search q(A);
                        ans = q.result;
                    }
                }
                verify(A, ans);
                ++verified;
            }
    }
    cout << verified << " pivot partitions verified, at most 12 rectangles each\n";
    cout << by_generators << " by generators, " << by_splits << " by splits, " << by_search
         << " by search\n";
    assert(verified == 118492 && by_generators == 117843 && by_splits == 603 && by_search == 46);
}

int main() {
    init();
    generate();
    cout << sorted_count << " sorted coefficient tuples, " << types << " eligible, " << forms.size()
         << " forms\n";
    assert(sorted_count == 6435 && types == 90 && forms.size() == 841899);
    vector<int> idx(forms.size());
    iota(idx.begin(), idx.end(), 0);
    visit(~u64(0), idx);
    cout << orbits.size() << " row orbits, " << eligible << " eligible, " << tests.size()
         << " retained\n";
    assert(orbits.size() == 164781 && eligible == 52777 && tests.size() == 471);
    solve();
}
