// Count all binary tables Y with X's margins and rank(Y-X) <= 2 over the reals.
// Input: the binary rows of X, one string per line. Output: nonempty cells
// (number of row directions, column directions, changed rows, changed columns, count).
// A direction identifies a nonzero vector with its negative.
#include <algorithm>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Table = std::vector<Mask>;
using Count = unsigned __int128;
constexpr int limit = 14;
struct Counts {
    Count cell[5][5][limit + 1][limit + 1]{};
};

static Table transpose(const Table& x) {
    Table y(x.size());
    for (unsigned i = 0; i < x.size(); ++i)
        for (unsigned j = 0; j < x.size(); ++j)
            if (x[i] & (1u << j)) y[j] |= 1u << i;
    return y;
}

// A rank-one difference is uv^T. Record supp(u) and the two signs of v.
// Multiplicity matters: several different u may have the same support.
struct Move {
    Mask rows, plus, minus;
};

struct RankOne {
    const Table& x;
    std::vector<Move> moves;

    void visit(unsigned i, Mask rows, int balance, Mask plus, Mask minus) {
        if (!plus || !minus || std::abs(balance) > int(x.size() - i)) return;
        if (i == x.size()) {
            if (!rows) return;
            for (Mask p = plus; p; p = (p - 1) & plus)
                for (Mask m = minus; m; m = (m - 1) & minus)
                    if (std::popcount(p) == std::popcount(m))
                        moves.push_back({rows, p, m});
            return;
        }
        visit(i + 1, rows, balance, plus, minus);
        Mask used = rows | (1u << i);
        visit(i + 1, used, balance + 1, plus & ~x[i], minus & x[i]);
        // Normalize the first nonzero coordinate of u to +1.
        if (rows) visit(i + 1, used, balance - 1, plus & x[i], minus & ~x[i]);
    }

    void count(Counts& out) {
        Mask all = (1u << x.size()) - 1;
        visit(0, 0, 0, all, all);
        for (size_t i = 0; i < moves.size(); ++i) {
            auto [a, p, m] = moves[i];
            Mask u = p | m;
            ++out.cell[1][1][std::popcount(a)][std::popcount(u)];
            for (size_t j = 0; j < i; ++j) {
                auto [b, q, t] = moves[j];
                if (a & b) continue;
                // Columns in these two row coordinates have four possible
                // directions: the axes, equal signs and opposite signs.
                Mask v = q | t;
                int dirs = bool(u & ~v) + bool(v & ~u)
                         + bool((p & q) | (m & t)) + bool((p & t) | (m & q));
                if (dirs >= 2)
                    ++out.cell[2][dirs][std::popcount(a | b)][std::popcount(u | v)];
            }
        }
    }
};

// Three directions on each side. A nonzero row has label (i,u), a nonzero
// column (j,v). Their entry is u*v*K[i][j], where K is the signed cycle.
struct Cycle {
    const Table& x;
    Counts& out;
    static constexpr int k[3][3] = {{0,1,-1}, {-1,0,1}, {1,-1,0}};
    struct Label { int type, sign; };
    struct Options {
        int size = 0;
        Label label[6];
        void add(int type, int sign) { label[size++] = {type, sign}; }
    };
    int first[3]{}, sign[3]{}, balance[3]{}, row_sum[3]{};
    Options col[limit]{}, row[limit]{};
    Mask plus[3]{}, minus[3]{};
    int nrows = 0;

    void fill_rows(int left, int nr, int nc) {
        int lo = std::min({row_sum[0], row_sum[1], row_sum[2]});
        int hi = std::max({row_sum[0], row_sum[1], row_sum[2]});
        // Equal signed class totals are necessary and sufficient for balance.
        if (hi - lo > left) return;
        if (!left) {
            ++out.cell[3][3][nr][nc];
            return;
        }
        const Options& opts = row[left - 1];
        fill_rows(left - 1, nr, nc);
        for (int j = 0; j < opts.size; ++j) {
            auto [type, u] = opts.label[j];
            row_sum[type] += u;
            fill_rows(left - 1, nr + 1, nc);
            row_sum[type] -= u;
        }
    }

    void finish(int nc) {
        if (balance[0] != balance[1] || balance[1] != balance[2]) return;
        Mask up[3], down[3];
        for (int t = 0; t < 3; ++t) {
            if (!(plus[t] | minus[t])) return;
            up[t] = plus[(t+1)%3] | minus[(t+2)%3];
            down[t] = minus[(t+1)%3] | plus[(t+2)%3];
            row_sum[t] = sign[t];
        }
        nrows = 0;
        for (int i = first[0] + 1; i < int(x.size()); ++i) {
            if (i == first[1] || i == first[2]) continue;
            Options& opts = row[nrows];
            opts.size = 0;
            for (int t = 0; t < 3 && first[t] < i; ++t) {
                Mask bits = x[i] & (up[t] | down[t]);
                if (bits == down[t]) opts.add(t, 1);
                if (bits == up[t]) opts.add(t, -1);
            }
            if (opts.size) ++nrows;
        }
        fill_rows(nrows, 3, nc);
    }

    // Each column may be zero or take one of at most two compatible labels.
    void fill_cols(int left, int nc) {
        if (!left) {
            finish(nc);
            return;
        }
        const Options& opts = col[left - 1];
        fill_cols(left - 1, nc);
        for (int j = 0; j < opts.size; ++j) {
            auto [type, v] = opts.label[j];
            Mask& bits = v == 1 ? plus[type] : minus[type];
            bits |= 1u << (left - 1);
            balance[type] += v;
            fill_cols(left - 1, nc + 1);
            balance[type] -= v;
            bits ^= 1u << (left - 1);
        }
    }

    void count() {
        int n = int(x.size());
        // Three first occurrences, sorted; the first sign fixes the global flip.
        for (first[0] = 0; first[0] < n; ++first[0])
        for (first[1] = first[0]+1; first[1] < n; ++first[1])
        for (first[2] = first[1]+1; first[2] < n; ++first[2])
        for (int flip = 0; flip < 4; ++flip) {
            sign[0] = 1;
            sign[1] = (flip & 1) ? -1 : 1;
            sign[2] = (flip & 2) ? -1 : 1;
            for (int j = 0; j < n; ++j) {
                col[j].size = 0;
                for (int t = 0; t < 3; ++t)
                    for (int v : {-1, 1}) {
                        bool ok = true;
                        for (int i = 0; i < 3; ++i) {
                            int bit = (x[first[i]] >> j) & 1;
                            int y = bit + sign[i]*k[i][t]*v;
                            if (y < 0 || y > 1) ok = false;
                        }
                        if (ok) col[j].add(t, v);
                    }
            }
            fill_cols(n, 0);
        }
    }
};

static std::string decimal(Count n) {
    if (n < 10) return std::to_string(unsigned(n));
    return decimal(n/10) + char('0' + n%10);
}

int main() try {
    Table x;
    std::string line;
    size_t width = 0;
    while (std::cin >> line) {
        if (!width) width = line.size();
        if (x.size() >= limit || line.size() != width || line.size() > limit ||
            line.find_first_not_of("01") != std::string::npos)
            throw std::runtime_error("expected binary square of order 1 through 14");
        Mask bits = 0;
        for (unsigned j = 0; j < line.size(); ++j)
            bits |= Mask(line[j] - '0') << j;
        x.push_back(bits);
    }
    int n = int(x.size());
    if (!n || int(width) != n) throw std::runtime_error("expected a square");
    Counts out{}, check{};
    out.cell[0][0][0][0] = 1;
    RankOne{x, {}}.count(out);
    RankOne{transpose(x), {}}.count(check);
    // Transposition recounts the common cases (1,1), (2,2).
    // Keep these once, then add the cases with more than two row directions.
    for (int i = 1; i <= n; ++i)
        for (int j = 1; j <= n; ++j) {
            for (int d : {1, 2})
                if (out.cell[d][d][i][j] != check.cell[d][d][j][i])
                    throw std::logic_error("transpose mismatch");
            for (int d : {3, 4})
                out.cell[d][2][i][j] = check.cell[2][d][j][i];
        }
    Cycle{x, out}.count();
    for (int a = 0; a <= 4; ++a)
        for (int b = 0; b <= 4; ++b)
            for (int i = 0; i <= n; ++i)
                for (int j = 0; j <= n; ++j)
                    if (Count w = out.cell[a][b][i][j])
                        std::cout << a << ' ' << b << ' ' << i << ' ' << j
                                  << ' ' << decimal(w) << '\n';
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
