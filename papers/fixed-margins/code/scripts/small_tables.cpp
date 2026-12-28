// Exact rank distribution of small 0/1 tables with constant row sums and constant column sums,
// and a test of the switch lemma of the paper on every deficient table.
//
// c++ -std=c++20 -O3 small_tables.cpp -o /tmp/small_tables && /tmp/small_tables
//
// By symmetry of the columns the first row is fixed. The other rows are listed as a multiset, and each multiset
// counts for (m-1)!/(product of the factorials of the multiplicities) orders. The rank is computed modulo two
// primes near 2^31, and the larger value is taken. Every minor of a table of order at most eight is below 2^31
// (Hadamard: 8^4 = 4096), so one prime above 4096 is already enough and the second is a check of the program.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i128 = __int128;

static u64 power(u64 a, u64 e, u64 p) { u64 r = 1; for (; e; e >>= 1, a = a * a % p) if (e & 1) r = r * a % p; return r; }

static int rank_mod(const std::vector<u32>& rows, int n, u64 p) {
    std::vector<std::vector<u64>> a(rows.size(), std::vector<u64>(n));
    for (size_t i = 0; i < rows.size(); i++) for (int j = 0; j < n; j++) a[i][j] = rows[i] >> j & 1;
    int r = 0;
    for (int j = 0; j < n && r < (int)rows.size(); j++) {
        size_t k = r;
        while (k < rows.size() && !a[k][j]) k++;
        if (k == rows.size()) continue;
        std::swap(a[r], a[k]);
        u64 inv = power(a[r][j], p - 2, p);
        for (size_t i = r + 1; i < rows.size(); i++) if (a[i][j]) {
            u64 f = p - a[i][j] * inv % p;
            for (int l = j; l < n; l++) a[i][l] = (a[i][l] + f * a[r][l]) % p;
        }
        r++;
    }
    return r;
}
static int rank(const std::vector<u32>& rows, int n) {
    int a = rank_mod(rows, n, 2147483647), b = rank_mod(rows, n, 2147483629);
    if (a != b) { std::puts("ranks modulo the two primes differ"); std::exit(1); }
    return a;
}
// Is there a switch that raises the rank by one?
static bool can_rise(std::vector<u32> t, int n, int r) {
    for (size_t i = 0; i < t.size(); i++) for (size_t k = i + 1; k < t.size(); k++) {
        u32 d = t[i] & ~t[k], e = t[k] & ~t[i];
        for (int a = 0; a < n; a++) if (d >> a & 1) for (int b = 0; b < n; b++) if (e >> b & 1) {
            u32 f = 1u << a | 1u << b;
            t[i] ^= f; t[k] ^= f;
            int s = rank(t, n);
            t[i] ^= f; t[k] ^= f;
            if (s > r + 1) { std::puts("a switch changed the rank by more than one"); std::exit(1); }
            if (s == r + 1) return true;
        }
    }
    return false;
}

struct Search {
    int m, n, d, c;
    std::vector<u32> types, table;
    std::vector<int> need;
    std::map<int, i128> count, stuck;
    u64 cases = 0;
    void leaf() {
        i128 w = 1;
        for (int i = 2; i < m; i++) w *= i;
        for (int i = 1, run = 1; i < m; i++) {
            run = (i > 1 && table[i] == table[i - 1]) ? run + 1 : 1;
            w /= run;
        }
        int r = rank(table, n);
        cases++;
        count[r] += w;
        if (r < std::min(m, n) && !can_rise(table, n, r)) stuck[r] += w;
    }
    void go(size_t from) {
        int left = m - (int)table.size();
        if (!left) { leaf(); return; }
        u32 open = 0, forced = 0;
        for (int j = 0; j < n; j++) {
            if (need[j] > left) return;
            if (need[j]) open |= 1u << j;
            if (need[j] == left) forced |= 1u << j;
        }
        for (size_t t = from; t < types.size(); t++) {
            u32 x = types[t];
            if ((x & ~open) || (forced & ~x)) continue;
            for (int j = 0; j < n; j++) need[j] -= x >> j & 1;
            table.push_back(x);
            go(t);
            table.pop_back();
            for (int j = 0; j < n; j++) need[j] += x >> j & 1;
        }
    }
    void run() {
        for (u32 x = 0; x < 1u << n; x++) if (std::popcount(x) == d) types.push_back(x);
        need.assign(n, c);
        u32 first = (1u << d) - 1;
        table = {first};
        for (int j = 0; j < d; j++) need[j]--;
        go(0);
        i128 total = 0, deficient = 0;
        for (auto& [r, w] : count) { w *= (i128)types.size(); total += w; if (r < std::min(m, n)) deficient += w; }
        std::printf("%dx%d, row sum %d, column sum %d: %llu tables. Ranks", m, n, d, c, (unsigned long long)total);
        for (auto [r, w] : count) std::printf(" %d: %llu", r, (unsigned long long)w);
        std::printf(". Deficient %.4f, 1/binom(n,d) = %.2e. Deficient tables without a rank-raising switch:", (double)deficient / (double)total, 1.0 / types.size());
        for (auto [r, w] : stuck) std::printf(" %llu of rank %d", (unsigned long long)(w * (i128)types.size()), r);
        std::puts(stuck.empty() ? " none" : "");
        std::fflush(stdout);
    }
};

// The table of the remark after the lemma, whose column sums are not constant.
static void irregular() {
    std::vector<u32> t;
    for (const char* s : {"10000", "10000", "01000", "01100", "10011"}) { u32 x = 0; for (int j = 0; j < 5; j++) if (s[j] == '1') x |= 1u << j; t.push_back(x); }
    int r = rank(t, 5);
    std::printf("Irregular 5x5 table: rank %d, a switch raises the rank: %s.", r, can_rise(t, 5, r) ? "yes" : "no");
    auto swap = [&](int i, int k, int a, int b) { u32 f = 1u << a | 1u << b; t[i] ^= f; t[k] ^= f; };
    swap(0, 3, 0, 1); int s = rank(t, 5);
    swap(0, 4, 1, 3); int u = rank(t, 5);
    std::printf(" Two switches give ranks %d and %d.\n", s, u);
}

int main() {
    irregular();
    for (int n = 2; n <= 8; n++) for (int m = 2; m <= n; m++) for (int d = 1; d < n; d++)
        if (d * m % n == 0 && 2 * d <= n) { Search s{m, n, d, d * m / n, {}, {}, {}, {}, {}, 0}; s.run(); }
}
