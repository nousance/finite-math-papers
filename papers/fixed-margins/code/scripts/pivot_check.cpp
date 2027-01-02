// Independent audit by the lexicographically first independent pair of rows.
// This algorithm does not use the cycle classification or rank-one decomposition.
#include <algorithm>
#include <cstdlib>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = unsigned;
using Count = unsigned __int128;
constexpr int max_n = 14;
int n;
Mask all, ones[1 << max_n], zeros[1 << max_n];
struct Word {
    Mask plus, minus, supp;
};
std::vector<Word> allowed[max_n];

// For each observed subset of column directions under the two pivots,
// precompute all ternary patterns of a row in their span, up to sign.
// Store its values on two representative columns as the sum constraints.
struct Template {
    int a, b, dx, dy, ex, ey;
    int len = 0;
    int z[4][4]{};
};
Template patterns[16];
void setup() {
    int d[4] = {1,0,1,1}, e[4] = {0,1,1,-1};
    for (Mask bits = 1; bits < 16; ++bits) {
        if (std::popcount(bits) < 2) continue;
        Template& f = patterns[bits];
        f.a = std::countr_zero(bits);
        f.b = std::countr_zero(bits & (bits - 1));
        f.dx = d[f.a]; f.dy = d[f.b]; f.ex = e[f.a]; f.ey = e[f.b];
        int det = f.dx*f.ey - f.dy*f.ex;
        for (int x : {0, 1})
        for (int y : {-1,0,1}) {
            if (!x && y <= 0) continue;
            int alpha = x*f.ey - y*f.ex;
            int beta = y*f.dx - x*f.dy;
            bool ok = true;
            for (int k = 0; k < 4; ++k) {
                int val = alpha*d[k] + beta*e[k];
                if ((bits >> k & 1) && (val % det || std::abs(val/det) > 1)) ok = false;
                f.z[f.len][k] = val/det;
            }
            if (ok) f.len++;
        }
    }
}

struct Search {
    Mask rows[8];
    int x[8], y[8];
    int types;
    Count total[5]{};
    std::uint64_t pairs = 0;

    std::uint64_t extend(Mask free, int u, int v) {
        if (!free) return (u == 0 && v == 0);
        if (std::max(std::abs(u), std::abs(v)) > std::popcount(free)) return 0;
        Mask pick = free & -free;
        free ^= pick;
        auto count = extend(free, u, v);
        for (int i = 0; i < types; ++i)
            if (pick & rows[i])
                count += extend(free, u+x[i], v+y[i]);
        return count;
    }

    void pair(int i, int j, Word d, Word e) {
        Mask p[] = {d.plus & ~e.supp, e.plus & ~d.supp, d.plus & e.plus, d.plus & e.minus};
        Mask m[] = {d.minus & ~e.supp, e.minus & ~d.supp, d.minus & e.minus, d.minus & e.plus};
        Mask bits = bool(p[0]|m[0]) | (bool(p[1]|m[1]) << 1) |
                      (bool(p[2]|m[2]) << 2) | (bool(p[3]|m[3]) << 3);
        if (std::has_single_bit(bits)) return;
        ++pairs;
        const auto& f = patterns[bits];
        Mask free = 0;
        types = 0;
        int possible = 0;
        for (int t = 0; t < f.len; ++t) {
            Mask plus = 0, minus = 0;
            for (int k = 0; k < 4; ++k) {
                if (f.z[t][k] > 0) { plus |= p[k]; minus |= m[k]; }
                if (f.z[t][k] < 0) { plus |= m[k]; minus |= p[k]; }
            }
            // Rows before j can only be multiples of the first pivot.
            int after = ((plus | minus) == d.supp && (plus == d.plus || plus == d.minus)) ? i : j;
            Mask later = (all << (after + 1)) & ~(1u << j);
            for (int sign : {1,-1}) {
                Mask use = later & zeros[plus] & ones[minus];
                if (use) {
                    rows[types] = use;
                    x[types] = sign*f.z[t][f.a];
                    y[types] = sign*f.z[t][f.b];
                    possible |= (1 << (x[types]+1)) | (1 << (y[types]+4));
                    ++types;
                    free |= use;
                }
                std::swap(plus, minus);
            }
        }
        int u = f.dx + f.ex, v = f.dy + f.ey;
        if ((u && !(possible & (1 << (1-(u>0 ? 1 : -1))))) ||
            (v && !(possible & (1 << (4-(v>0 ? 1 : -1)))))) return;
        total[std::popcount(bits)] += extend(free, u, v);
    }
};

std::string decimal(Count n) {
    if (n < 10) return std::to_string(unsigned(n));
    return decimal(n/10) + char('0' + n%10);
}

int main() try {
    std::string line;
    std::vector<Mask> x;
    size_t width = 0;
    while (std::cin >> line) {
        Mask row = 0;
        if (!width) width = line.size();
        if (x.size() >= max_n || line.size() > max_n || line.size() != width ||
            line.find_first_not_of("01") != std::string::npos)
            throw std::runtime_error("expected a binary square of order at most 14");
        for (unsigned i = 0; i < line.size(); ++i) row |= Mask(line[i]-'0') << i;
        x.push_back(row);
    }
    n = int(x.size());
    if (!n || n > max_n || int(width) != n) throw std::runtime_error("bad size");
    all = (1u << n) - 1;
    for (Mask mask = 0; mask <= all; ++mask)
        for (int i = 0; i < n; ++i) {
            if ((x[i] & mask) == mask) ones[mask] |= 1u << i;
            if (!(x[i] & mask)) zeros[mask] |= 1u << i;
        }
    for (int i = 0; i < n; ++i)
        for (Mask y = 0; y <= all; ++y)
            if (x[i] != y && std::popcount(y) == std::popcount(x[i]))
                allowed[i].push_back({y & ~x[i], x[i] & ~y, x[i] ^ y});
    // Given the first changed row, choose later copies and negatives.
    unsigned binom[max_n+1][max_n+2]{};
    for (int i = 0; i <= n; ++i) {
        binom[i][0] = 1;
        for (int j = 1; j <= i; ++j) binom[i][j] = binom[i-1][j-1]+binom[i-1][j];
    }
    Count rank_one = 0;
    for (int i = 0; i < n; ++i) {
        Mask later = all << (i+1);
        for (auto w : allowed[i]) {
            int a = std::popcount(later & zeros[w.plus] & ones[w.minus]);
            int b = std::popcount(later & zeros[w.minus] & ones[w.plus]);
            rank_one += binom[a+b][a+1];
        }
    }
    std::cout << "rank one " << decimal(rank_one) << '\n';
    setup();
    Search s{};
    for (int i = 0; i < n; ++i)
        for (int j = i+1; j < n; ++j)
            for (auto d : allowed[i])
                for (auto e : allowed[j])
                    s.pair(i,j,d,e);
    std::cout << "independent pivot-row pairs " << s.pairs << '\n';
    for (int j = 2; j <= 4; ++j)
        std::cout << j << " column directions " << decimal(s.total[j]) << '\n';
    Count rank_two = s.total[2] + s.total[3] + s.total[4];
    std::cout << "rank two " << decimal(rank_two) << '\n';
    std::cout << "ball " << decimal(1 + rank_one + rank_two) << '\n';
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
