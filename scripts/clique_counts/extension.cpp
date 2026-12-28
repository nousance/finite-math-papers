// Check "Adding a point" in How many clique counts are possible?
// c++ -std=c++20 -O3 extension.cpp -o extension && ./extension
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>

namespace {
using Value = std::int64_t;
using Marks = std::uint32_t;

int threshold(int n) {
    if (n == 33) return 68967951;
    if (n == 32) return 34823695;
    __uint128_t power = 1;
    for (int i = 1; i < n; ++i) power *= 7;
    return int(power >> (2 * (n - 1)));
}

int sperner(int r) {
    int result = 1;
    for (int i = 1; 2 * i <= r; ++i) result = result * (r + 1 - i) / i;
    return result;
}

// F_s(r,b,q). Here r <= 16, b,q <= 32. Even a prefix sum is at most
// 16 * 2^16 * 2^32. Evaluate all child calls before reusing the prefix table.
Value upper(int r, int b, int s, int q) {
    if (!s) return Value(1) << std::min(b, q);
    static Value cache[17][33][17][33];
    Value& answer = cache[r][b][s][q];
    if (answer) return answer;
    Value child[33]{};
    int first = std::max(0, b - sperner(r - 1));
    for (int d = first; d <= b; ++d)
        child[d] = upper(r - 1, b - d, s - 1, q);

    // Best sum by prefix length, final incidence and capped incidence sum.
    // A value of -1 marks an infeasible prefix.
    static Value prefix[17][33][65];
    for (int i = 0; i <= r; ++i)
        for (int d = 0; d <= b; ++d)
            std::fill_n(prefix[i][d], 2 * b + 1, -1);
    prefix[0][0][0] = 0;
    for (int i = 1; i <= r; ++i) {
        int required = i == r ? 2 * b : b - sperner(r - i);
        for (int t = 0; t <= 2 * b; ++t) {
            Value best = -1;
            for (int d = 0; d <= b; ++d) {
                // Any previous incidence at most d is allowed.
                best = std::max(best, prefix[i - 1][d][t]);
                if (best < 0 || t + d < required) continue;
                Value& next = prefix[i][d][std::min(2 * b, t + d)];
                next = std::max(next, best + child[d]);
            }
        }
    }
    Value maximum = 0;
    for (int d = 0; d <= b; ++d)
        maximum = std::max(maximum, prefix[r][d][2 * b]);
    return answer = maximum / s;
}

// Place each multiset of n-4 up-sets over the core. The low two bits name
// points 1 and 2, with the optional relation 1 < 2.
void seed(std::vector<Marks>& counts, int n, Marks bit, bool relation) {
    std::vector<unsigned> upsets;
    for (unsigned u = 0; u < 8; ++u)
        if (!relation || (u & 3) != 1) upsets.push_back(u);
    std::array<int, 8> c{};
    auto visit = [&](auto&& self, int left, std::size_t first) -> void {
        if (left) {
            for (std::size_t j = first; j < upsets.size(); ++j) {
                unsigned u = upsets[j];
                for (unsigned s = 0; s < 8; ++s) if (!(s & u)) ++c[s];
                self(self, left - 1, j);
                for (unsigned s = 0; s < 8; ++s) if (!(s & u)) --c[s];
            }
            return;
        }
        auto A = [&](unsigned J) {
            int total = 0;
            for (unsigned s = 0; s < 8; ++s)
                if (!(s & ~J) && (!relation || (s & 3) != 3))
                    total += 1 << c[s];
            return total;
        };
        int all = A(7);
        for (unsigned u : upsets) {
            unsigned J = 7 ^ u;
            int part = A(J);
            for (int d = 0; d <= c[J]; ++d)
                counts[all + (part >> d)] |= bit;
        }
    };
    visit(visit, n - 4, 0);
}

bool check(bool extra) {
    const int limit = threshold(extra ? 33 : 31);
    // Bit zero stands for base(y) points. Every seed target is at least 7.
    auto base = [extra](int y) { return extra ? 1 + (y > 2) + (y > 4) : 1; };
    std::vector<Marks> counts(limit + 1);
    counts[2] = 1;
    for (int i = 6; i <= 18; ++i)
        for (bool relation : {false, true})
            seed(counts, i, Marks(1) << (i - base(7)), relation);

    for (int y = 2; y <= limit; ++y) {
        Marks from = counts[y];
        auto insert = [&](int target, int added) {
            if (target > limit) return;
            int shift = base(y) + added - base(target);
            // Each added point can at most double the count, so shift >= 0.
            if (shift < 32) counts[target] |= from << shift;
        };
        insert(y + 1, 1);
        insert(y + 2, 1);
        for (int x = 2; x <= std::min(y, limit / y); ++x) {
            if (!counts[x]) continue;
            int cost = base(x) + std::countr_zero(counts[x]);
            insert(x * y, cost);
            if (extra) insert(x * y + 4, cost + 1);
        }
    }

    for (int n = extra ? 32 : 15; n <= (extra ? 33 : 31); ++n) {
        Value maximum = 0;
        int best_w = 0;
        for (int w = 1; w <= 16 && w < n; ++w) {
            int m = n - w;
            if (m > sperner(w)) continue;
            Value sum = 0;
            for (int s = 0; s <= std::min(w, m); ++s)
                sum += upper(w, m, s, m - s);
            if (sum > maximum) {
                maximum = sum;
                best_w = w;
            }
        }
        int y = n + 2;
        Marks bit = Marks(1) << (n + 1 - base(y));
        while (y <= limit && (counts[y] & bit)) ++y;
        int gap = y <= limit ? y : 0;
        int h = threshold(n);
        std::printf("%2d %2d %10lld %10d %10d\n", n, best_w, (long long)maximum, h, gap);
        if (maximum > h || (1 << (n - 7)) > h || 3 * (n - 1) > h || y <= h)
            return false;
        if (n >= 29) {
            constexpr int maxima[] = {5291535, 9572703, 17948175, 34823695, 68967951};
            constexpr int gaps[] = {6856079, 11658239, 0, 41205239, 0};
            if (maximum != maxima[n - 29] || best_w != (n == 30 ? 8 : 7) || gap != gaps[n - 29])
                return false;
        }
    }
    return true;
}
}

int main() {
    std::puts(" n  w    maximum        H_n   first omission (0 if none)");
    return check(false) && check(true) ? 0 : 1;
}
