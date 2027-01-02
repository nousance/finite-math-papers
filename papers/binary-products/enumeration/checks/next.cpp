// Exact rank-seven enumeration by growth of completed sets of projective points.
// See arguments/Next.md. No external data files or prior counts are used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
#ifndef PROJECTIVE_RANK
#define PROJECTIVE_RANK 7
#endif
constexpr int R = PROJECTIVE_RANK;
static_assert(1 <= R && R <= 7);
constexpr int N = 1 << (R-1);
constexpr int group_size = [] {
    int n = N;
    for (int i=1; i<=R; ++i) n *= i;
    return n;
}();
using Word = std::uint64_t;
using Row = std::array<int, R>;
// Optional replay varies the field, row basis and orbit representatives.
#ifdef NEXT_ALTERNATE
constexpr bool alternate = true;
#else
constexpr bool alternate = false;
#endif
constexpr int prime = alternate ? 41 : 37;
constexpr Word cube = ~Word{0} >> (64-N);

void check(bool ok) {
    if (!ok) throw std::logic_error("inconsistent census");
}

constexpr Word bit(int i) {
    return Word{1} << i;
}

int take(Word& v) {
    const int i = std::countr_zero(v);
    v ^= bit(i);
    return i;
}

constexpr int mod(int x) {
    const int y = x % prime;
    return y < 0 ? y + prime : y;
}

constexpr int inverse(int x) {
    for (int i = 1; i < prime; ++i)
        if (x * i % prime == 1) return i;
    throw std::runtime_error("noninvertible pivot");
}

constexpr Row signs(int x) {
    Row row{};
    for (int k = 0; k < R; ++k) row[k] = 1-2*((x >> k) & 1);
    return row;
}

// For each point p of the cube find its coordinates on a basis of D,
// or record that it is outside span(D). Right-multiply the cube by
// elementary matrices, retaining the same operations applied to I.
struct Section {
    std::array<Row,N> points;
    std::array<Row,R> axes{};
    std::array<Word,N> accepts{};
    Word span = 0;
    Word tests;
    int rank = 0;

    static Word validity(const Row& row, int r) {
        // Evaluate in order of increasing binary labels, positive last sign.
        int values[N];
        values[0] = std::accumulate(row.begin(),row.begin()+r,0);
        Word mask = 0;
        const int n = 1 << (r-1);
        for (int j = 1; j < n; ++j)
            values[j] = values[j & (j-1)] - 2*row[std::countr_zero(unsigned(j))];
        for (int j = 0; j < n; ++j) {
            const int v = mod(values[j]);
            if (v == 1 || v == prime-1) mask |= bit(j);
        }
        return mask;
    }

    explicit Section(Word d) {
        for (int j = 0; j < R; ++j) axes[j][j] = 1;
        for (int x = 0; x < N; ++x) points[x] = signs(x);
        for (Word v = d; v && rank < R;) {
            const int p = alternate ? 63-std::countl_zero(v) : std::countr_zero(v);
            v ^= bit(p);
            int j = rank;
            while (j < R && points[p][j] == 0) ++j;
            if (j == R) continue;
            const int inv = inverse(mod(points[p][j]));
            Row pivot = points[p];
            std::swap(pivot[rank],pivot[j]);
            auto transform = [&](Row& row) {
                std::swap(row[rank],row[j]);
                if (!row[rank]) return;
                const int t = mod(row[rank]*inv);
                for (int k = 0; k < R; ++k) row[k] = mod(row[k]-t*pivot[k]);
                row[rank] = t;
            };
            for (Row& row : points) transform(row);
            for (Row& row : axes) transform(row);
            ++rank;
        }
        check(rank >= 1);
        tests = rank == R ? cube : bit(1 << (rank-1))-1;
        for (int p = 0; p < N; ++p) {
            int j = rank;
            while (j < R && points[p][j] == 0) ++j;
            if (j < R) continue;
            span |= bit(p);
            accepts[p] = validity(points[p],rank);
            if (d & bit(p)) tests &= accepts[p];
        }
        check((d & ~span) == 0 && std::popcount(tests) >= rank);
        check(closure(tests) == d);
    }

    Word closure(Word family) const {
        Word result = 0;
        for (Word v = span; v;) {
            const int p = take(v);
            if (!(family & ~accepts[p])) result |= bit(p);
        }
        return result;
    }

    // Determine support of each actual form on the original axes.
    std::string profile() const {
        check(rank == R);
        std::string masks;
        for (Word v = tests; v;) {
            const Row y = signs(take(v));
            int support = 0;
            for (int i = 0; i < R; ++i)
                if (mod(std::inner_product(y.begin(),y.end(),axes[i].begin(),0)))
                    support |= 1 << i;
            check(support > 0);
            masks.push_back(char(support));
        }
        std::sort(masks.begin(),masks.end());
        return masks;
    }
};

// Canonicalize a set of projective points by selecting a point first.
// Send it to all positive signs. Use its nearer orientation,
// ignoring axis incidences for ties. Color each axis by its counts in those 1-, 2-,
// and 3-element subsets. All orders within equal colors are tried.
// This uses no pairwise column-distance ordering.
struct Orbits {
    std::array<std::array<Word, 4>,N> shells{};
    std::array<std::array<std::array<Word,3>,R>,N> incidence{};

    Orbits() {
        for (int origin = 0; origin < N; ++origin) {
            for (int v = 0; v < N; ++v) {
                int u = origin ^ v;
                if (std::popcount(unsigned(u)) > R/2) u ^= (1 << R)-1;
                int radius = std::popcount(unsigned(u));
                shells[origin][radius] |= bit(v);
                if (2*radius == R) continue;
                for (int j = 0; j < R; ++j)
                    if (u & (1 << j)) incidence[origin][j][radius-1] |= bit(v);
            }
        }
    }

    static Word move(Word mask, int origin, const Row& order) {
        Word out = 0;
        while (mask) {
            const int v = take(mask) ^ origin;
            int label = 0;
            for (int j = 0; j < R-1; ++j)
                label |= (((v >> order[j]) ^ (v >> order[R-1])) & 1) << j;
            out |= bit(label);
        }
        return out;
    }

    static Word best_order(Word mask, int origin, const Row& colors, Row& order, int start) {
        if (start == R) return move(mask, origin, order);
        int end = start+1;
        while (end < R && colors[order[end]] == colors[order[start]]) ++end;
        Word best = cube;
        do {
            best = std::min(best, best_order(mask, origin, colors, order, end));
        } while (std::next_permutation(order.begin()+start, order.begin()+end));
        return best;
    }

    // A bounded direct-mapped cache. A collision just evicts an entry.
    struct Entry { Word mask, key; };
    std::vector<Entry> cache = std::vector<Entry>(1 << 20);

    Word key(Word mask) {
        auto& entry = cache[(mask * Word{11400714819323198485ULL}) >> 44];
        if (entry.mask != mask) entry = Entry{mask,compute_key(mask)};
        return entry.key;
    }

    Word compute_key(Word mask) const {
        if (mask == cube) return cube;
        int top = -1;
        Word eligible = 0;
        for (Word v = mask; v;) {
            const int p = take(v);
            const int score = 65*std::popcount(mask & shells[p][alternate ? 2 : 1]) +
                std::popcount(mask & shells[p][alternate ? 1 : 2]);
            if (score > top) {
                top = score;
                eligible = 0;
            }
            if (score == top) eligible |= bit(p);
        }
        Word best = cube;
        while (eligible) {
            const int p = take(eligible);
            Row colors{};
            Row order{};
            for (int j = 0; j < R; ++j) {
                order[j] = j;
                for (Word filter : incidence[p][j])
                    colors[j] = 65*colors[j] + std::popcount(mask & filter);
            }
            std::sort(order.begin(), order.end(), [&](int i, int j) {
                return colors[i] == colors[j] ? i < j : colors[i] < colors[j];
            });
            best = std::min(best, best_order(mask, p, colors, order, 0));
        }
        return best;
    }
};

// Before finish, hold incoming incidences from strictly smaller completions.
// Afterwards count[i-min] counts i-element subsets with this completion orbit.
struct Counts {
    int min = 0;
    std::vector<Word> count;

    void add(const Counts& other, int shift, int factor) {
        const int start = other.min+shift;
        if (count.empty()) min = start;
        if (min > start) {
            count.insert(count.begin(),min-start,0);
            min = start;
        }
        const auto end = start-min+other.count.size();
        if (end > count.size()) count.resize(end);
        int pos = start-min;
        for (Word n : other.count) {
            const __uint128_t next = __uint128_t(n)*factor+count[pos];
            check(next <= ~Word{0});
            count[pos++] = Word(next);
        }
    }

    void finish(int size) {
        check(min >= 1 && min+int(count.size()) <= size+1);
        count.resize(size+1-min);
        // A set of size i is reached i times by adding one point.
        // The preceding (i-1)-set has size+1-i internal choices.
        Word last = 0;
        for (int i=min; i<=size; ++i) {
            const __uint128_t next = __uint128_t(last)*(size+1-i) + count[i-min];
            check(next % i == 0 && next / i <= ~Word{0});
            count[i-min] = last = Word(next / i);
        }
        check(last >= 1 && last <= group_size && group_size%last == 0);
    }
};

struct Census {
    Orbits symmetry;
    std::array<std::unordered_map<Word, Counts>,65> layers;
    std::unordered_map<std::string, Counts> profiles;
    std::array<__uint128_t,65> totals{};
    std::array<std::uint64_t,8> nodes{};
    Word transitions = 0;

    void process(int size,Word d, Counts& counts) {
        counts.finish(size);
        for (unsigned k=0; k<counts.count.size(); ++k)
            totals[counts.min+k] += counts.count[k];
        const Section section(d);
        ++nodes[section.rank];
        if (section.rank == R) profiles[section.profile()].add(counts,0,1);
        std::array<Word,64> children;
        int n = 0;
        for (Word v = cube ^ d; v;) {
            const int x = take(v);
            const Word child = (section.span & bit(x))
                ? section.closure(section.tests & section.accepts[x]) : d | bit(x);
            check((child & d) == d && child != d);
            children[n++] = child;
        }
        // Keep the full multiplicity, even if several additions have
        // the same completion or several completions are equivalent.
        std::sort(children.begin(), children.begin()+n);
        for (int i = 0; i < n;) {
            int j = i+1;
            while (j < n && children[j]==children[i]) ++j;
            const Word child = children[i];
            const int next = std::popcount(child);
            layers[next][symmetry.key(child)].add(counts,1,j-i);
            i = j;
            ++transitions;
        }
    }

    void run() {
        layers[1][1] = Counts{1,{N}};
        for (int size=1; size<=N; ++size) {
            auto& layer = layers[size];
            for (auto& [d,c] : layer) process(size,d,c);
            std::cerr << "size " << size << " orbits " << layer.size()
                      << " profiles " << profiles.size() << " transitions " << transitions
                      << " ranks";
            for (int i=1; i<=R; ++i) std::cerr << ' ' << nodes[i];
            std::cerr << '\n';
            layer.clear();
            layer.rehash(0);
        }
        Word expected = 1;
        for (int i = 1; i<=N; ++i) {
            expected = Word(__uint128_t(expected)*(N+1-i)/i);
            check(totals[i] == expected);
        }
        std::vector<std::string> keys;
        for (auto& [p,c] : profiles) keys.push_back(p);
        std::sort(keys.begin(),keys.end());
        for (auto& p : keys) {
            auto& c = profiles.at(p);
            std::cout << p.size();
            for (char v : p) std::cout << ' ' << int(v);
            std::cout << ' ' << c.min;
            for (Word n : c.count) std::cout << ' ' << n;
            std::cout << '\n';
        }
    }
};
} // namespace

int main() {
    Census{}.run();
}
