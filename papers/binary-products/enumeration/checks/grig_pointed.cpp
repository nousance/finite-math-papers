// Mark any basis of the complete compatible column family, whether or
// not its elements occur as columns. Independent of the prefix recurrence.
// See Pointed.md for the double count. No census file is an input.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using Mask = std::uint32_t;
using Counts = std::array<std::uint64_t, 33>;
using Coordinates = std::array<int, 6>;
constexpr int prime = 31;

void check(bool condition) {
    if (!condition) throw std::logic_error("inconsistent enumeration");
}

int take(Mask& v) {
    const int i = std::countr_zero(v);
    v ^= Mask{1} << i;
    return i;
}

int sign(int x, int i) {
    return 1 - 2 * ((x >> i) & 1);
}

int field(int x) {
    const int y = x % prime;
    return y < 0 ? y + prime : y;
}

// Projective points use r-1 low bits for signs and last coordinate +1.
// Translate each possible distinguished point to all-positive. The remaining
// coordinate signs can only be permuted. Sort axes by incidences in nearby
// points; ignore tied antipodal orientations. Try every order within ties.
class Cube {
    int r;
    std::array<std::array<Mask, 3>, 32> shells{};
    std::array<std::array<std::array<Mask, 2>, 6>, 32> axes{};

    Mask permute(Mask set, int base, const Coordinates& order) const {
        Mask result = 0;
        while (set) {
            const int x = take(set) ^ base;
            int y = 0;
            for (int i = 0; i < r-1; ++i) y |= ((x >> order[i]) & 1) << i;
            if ((x >> order.at(r-1)) & 1) y ^= n-1;
            result |= Mask{1} << y;
        }
        return result;
    }

    Mask minimize(Mask set, int base, Coordinates& order, const Coordinates& colors,
                  int start) const {
        if (start == r) return permute(set, base, order);
        int end = start+1;
        while (end < r && colors[order[start]] == colors[order[end]]) ++end;
        Mask best = full;
        do {
            best = std::min(best, minimize(set, base, order, colors, end));
        } while (std::next_permutation(order.begin()+start, order.begin()+end));
        return best;
    }

public:
    const int n;
    const Mask full;

    explicit Cube(int rank) : r(rank), n(1 << (r-1)), full((std::uint64_t{1} << n) - 1) {
        check(r >= 1 && r <= 6);
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                unsigned x = u ^ v;
                if (2 * std::popcount(x) > r) x ^= (1u << r)-1;
                const int d = std::popcount(x);
                if (d <= 2) shells[u][d] |= Mask{1} << v;
                if (d == 0 || 2*d == r) continue;
                check(d <= 2);
                for (int j = 0; j < r; ++j)
                    if (x & (1u << j)) axes[u][j][d-1] |= Mask{1} << v;
            }
        }
    }

    Mask canonical(Mask set) const {
        if (set == full) return set;
        int largest = -1;
        Mask origins = 0;
        for (Mask m = set; m;) {
            const int u = take(m);
            const int score = 33*std::popcount(set & shells[u][1]) +
                std::popcount(set & shells[u][2]);
            if (score > largest) {
                origins = 0;
                largest = score;
            }
            if (score == largest) origins |= Mask{1} << u;
        }
        Mask best = full;
        while (origins) {
            const int u = take(origins);
            Coordinates colors{}, order{};
            for (int j = 0; j < r; ++j) {
                colors[j] = 33*std::popcount(set & axes[u][j][0]) +
                    std::popcount(set & axes[u][j][1]);
                order[j] = j;
            }
            // Stable ordering starts each tie block in increasing order.
            for (int j = 1; j < r; ++j)
                for (int i = j; i && colors[order[i]] < colors[order[i-1]]; --i)
                    std::swap(order[i],order[i-1]);
            best = std::min(best, minimize(set, u, order, colors, 0));
        }
        return best;
    }

    // Return zero for a nonspanning set. Otherwise encode every compatible
    // test by its signs on a row basis. Signed minors up to order 7 have
    // determinant / 2^(order-1) at most 14, so 31 detects exact rank and
    // the bordered test for extension by each proposed sign.
    Mask tests(Mask set, Coordinates* axes_out = nullptr) const {
        std::array<int, 32> original{};
        std::array<Coordinates, 32> points{};
        int count = 0;
        while (set) {
            const int x = take(set);
            original[count] = x;
            for (int j = 0; j < r; ++j) points[count][j] = sign(x,j);
            ++count;
        }
        check(count >= r);
        for (int j = 0; j < r; ++j) {
            int next = j;
            while (next < count && points[next][j] == 0) ++next;
            if (next == count) return 0;
            std::swap(points[next], points[j]);
            std::swap(original[next], original[j]);
            // Right-multiply by the change taking this row to e_j.
            const Coordinates pivot = points[j];
            int inv = 1;
            while (field(inv*pivot[j]) != 1) {
                ++inv;
                check(inv < prime);
            }
            for (int i = j; i < count; ++i) {
                const int t = field(points[i][j]*inv);
                for (int k = 0; k < r; ++k)
                    points[i][k] = field(points[i][k] - t*pivot[k]);
                points[i][j] = t;
            }
        }
        Mask result = 0;
        for (int pattern = 0; pattern < n; ++pattern) {
            int i = r;
            for (; i < count; ++i) {
                int value = 0;
                for (int j = 0; j < r; ++j) value += sign(pattern,j)*points[i][j];
                if (field(value) != 1 && field(value) != prime-1) break;
            }
            if (i == count) result |= Mask{1} << pattern;
        }
        check(std::popcount(result) >= r);
        if (axes_out) {
            for (int x = 0; x < r; ++x) {
                int mark = 0;
                for (int l = 0; l < r-1; ++l)
                    mark |= int(sign(original[l],x) != sign(original[r-1],x)) << l;
                check((result & (Mask{1} << mark)) != 0);
                (*axes_out)[x] = mark;
            }
        }
        return result;
    }
};

struct Orbit {
    std::uint64_t weight = 0;
    std::vector<Mask> children;
    Counts spanning{};
};

void run(int r) {
    const Cube cube(r);
    std::vector<std::unordered_map<Mask,Orbit>> layer(cube.n+1);
    layer[cube.n][cube.full].weight = 1;
    std::uint64_t subsets = 1;
    std::size_t orbits = 0;
    // Top down: each subset of size i is reached from n-i larger subsets.
    for (int i = cube.n; i >= r; --i) {
        std::uint64_t observed = 0;
        orbits += layer[i].size();
        for (auto& [mask, node] : layer[i]) {
            if (i < cube.n) {
                check(node.weight % (cube.n-i) == 0);
                node.weight /= cube.n-i;
            }
            observed += node.weight;
            if (i == r) continue;
            node.children.reserve(i);
            for (Mask m = mask; m;) {
                const Mask child = cube.canonical(mask ^ (Mask{1} << take(m)));
                node.children.push_back(child);
                layer[i-1][child].weight += node.weight;
            }
        }
        check(observed == subsets);
        subsets = subsets * i / (cube.n - i + 1);
    }

    // Bottom up: every spanning j-subset survives i-j one-point deletions.
    for (int i = r; i <= cube.n; ++i) {
        for (auto& [mask,node] : layer[i]) {
            node.spanning[i] = (cube.tests(mask) != 0);
            for (Mask child : node.children) {
                const auto& lower = layer[i-1].at(child).spanning;
                for (int j = r; j < i; ++j) node.spanning[j] += lower[j];
            }
            for (int j = r; j < i; ++j) {
                check(node.spanning[j] % (i-j) == 0);
                node.spanning[j] /= i-j;
            }
            check((node.spanning[r] > 0) == (node.spanning[i] == 1));
        }
    }

    std::uint64_t total = 0;
    for (int i = r; i <= cube.n; ++i) {
        std::map<Counts,std::uint64_t> histogram;
        std::uint64_t spanning = 0;
        for (const auto& [mask,node] : layer[i]) {
            if (!node.spanning[i]) continue;
            spanning += node.weight;
            Coordinates marks{};
            const Mask raw = cube.tests(mask, &marks);
            const Mask q = cube.canonical(raw);
            const auto& counts = layer[std::popcount(q)].at(q).spanning;
            check(counts[r] > 0);
            for (int x = 0; x < r; ++x) {
                const Mask deleted = raw ^ (Mask{1} << marks[x]);
                Counts smaller{};
                if (std::popcount(deleted) >= r)
                    smaller = layer[std::popcount(deleted)].at(cube.canonical(deleted)).spanning;
                Counts pointed{};
                for (int j = r; j <= cube.n; ++j) {
                    check(smaller[j] <= counts[j]);
                    pointed[j] = counts[j] - smaller[j];
                }
                histogram[pointed] += node.weight;
            }
        }
        check(spanning == layer[cube.n].at(cube.full).spanning[i]);
        total += spanning;
        for (const auto& [counts, weight] : histogram) {
            check(weight*i % (r*cube.n) == 0);
            std::cout << r-1 << ' ' << i-1 << ' ' << weight*i/(r*cube.n);
            for (int j = r; j <= cube.n; ++j) std::cout << ' ' << counts[j];
            std::cout << '\n';
        }
    }
    std::cerr << "rank " << r << ": " << orbits << " orbits of subsets of size >= " << r
              << ", " << total << " spanning subsets\n";
}
} // namespace

int main() {
    for (int r = 5; r <= 6; ++r) run(r);
}
