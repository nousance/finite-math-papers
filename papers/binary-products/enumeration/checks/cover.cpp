// Independent coverage check for rank-seven signed supports.
// See arguments/Cover.md for the finite-field justification and the orbit proof.
// No code, form lists, or canonical keys are imported from the basic census.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
using Word = std::uint64_t;
using Row = std::array<int, 7>;
using Family = std::vector<Word>;
constexpr int prime = 37;
constexpr int cutoff = 14;
constexpr Word cube = ~Word{0};

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

constexpr Word bit(int i) {
    return Word{1} << i;
}

int take(Word& v) {
    const int i = std::countr_zero(v);
    v ^= bit(i);
    return i;
}

// Input file convention: bit i of a row label indicates a negative sign
// in coordinate i. Coordinate six always has positive sign.
constexpr int sign(int x, int i) {
    return 1 - 2 * ((x >> i) & 1);
}

constexpr int residue(int x) {
    const int y = x % prime;
    return y < 0 ? y + prime : y;
}

constexpr int inverse(int x) {
    for (int i = 1; i < prime; ++i)
        if (x * i % prime == 1) return i;
    throw std::runtime_error("noninvertible pivot");
}

void distinct(Family& v) {
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
}

// Change basis by *column* operations. At stage j, all previously selected
// rows are the corresponding unit vectors. Unselected rows are kept.
struct Section {
    std::array<Row, 64> vectors;
    std::array<int, 64> labels;
    int size = 0;

    bool reduce(Word mask) {
        size = 0;
        while (mask) {
            const int point = take(mask);
            labels[size] = point;
            for (int j = 0; j < 7; ++j) vectors[size][j] = sign(point, j);
            ++size;
        }
        for (int j = 0; j < 7; ++j) {
            int pos = j;
            while (pos < size && vectors[pos][j] == 0) ++pos;
            if (pos == size) return false;
            std::swap(labels[pos], labels[j]);
            std::swap(vectors[pos], vectors[j]);
            const int inv = inverse(residue(vectors[j][j]));
            const Row pivot = vectors[j];
            for (int i = j; i < size; ++i) {
                Row& row = vectors[i];
                if (row[j] == 0) continue;
                const int scale = residue(row[j] * inv);
                for (int k = 0; k < 7; ++k) row[k] = residue(row[k] - pivot[k]*scale);
                row[j] = scale;
            }
        }
        return true;
    }

    // A column type is fixed by its values on the selected row basis.
    // Return all of them, even when several have the same domain.
    Family tests(Word mask) const {
        Family result;
        for (int assignment = 0; assignment < 64; ++assignment) {
            Word negative = 0;
            int i = 0;
            for (; i < size; ++i) {
                int value = 0;
                for (int j = 0; j < 7; ++j)
                    value += vectors[i][j] * sign(assignment, j);
                const int t = residue(value);
                if (t == prime-1) negative |= bit(labels[i]);
                else if (t != 1) break;
            }
            if (i == size) result.push_back(std::min(negative, negative ^ mask));
        }
        std::sort(result.begin(), result.end());
        return result;
    }
};

// The 19 absolute residue classes 0..18 parameterize all coefficient
// shapes up to permutations and changes of signs over F_37.
Word domain(const Row& f) {
    Word mask = 0;
    for (int p = 0; p < 64; ++p) {
        int value = 0;
        for (int j = 0; j < 7; ++j) value += sign(p, j)*f[j];
        const int v = residue(value);
        if (v == 1 || v == prime-1) mask |= bit(p);
    }
    return mask;
}

struct Forms {
    Family all;
    std::size_t considered = 0;
    std::size_t spanning = 0;

    void orbit(Row form) {
        ++considered;
        Word mask = domain(form);
        if (std::popcount(mask) < cutoff) return;
        Section span;
        if (!span.reduce(mask)) return;
        ++spanning;
        do {
            // Enumerate signs by subsets of the nonzero positions, with
            // one distinguished sign fixed positive for projective types.
            Word choices = 0;
            for (int j = 0; j < 7; ++j) if (form[j]) choices |= bit(j);
            choices &= choices-1;
            Word changed = choices;
            for (;;) {
                Row signed_form = form;
                for (Word u = changed; u;) {
                    const int j = take(u);
                    signed_form[j] = -signed_form[j];
                }
                all.push_back(domain(signed_form));
                if (!changed) break;
                changed = (changed-1) & choices;
            }
        } while (std::next_permutation(form.begin(), form.end()));
    }

    void enumerate(Row prefix = {}, int j = 0) {
        if (j == 7) return orbit(prefix);
        for (int v = (j ? prefix[j-1] : 0); v <= prime/2; ++v) {
            prefix[j] = v;
            enumerate(prefix, j+1);
        }
    }
};

// Canonicalize a set of projective points by selecting a point first.
// Send it to all positive signs. Each resulting point has one orientation
// with <=3 negative signs. Color each axis by its counts in those 1-, 2-,
// and 3-element subsets. All orders within equal colors are tried.
// This uses no pairwise column-distance ordering.
struct Orbits {
    std::array<std::array<Word, 4>,64> shells{};
    std::array<std::array<std::array<Word,3>,7>,64> incidence{};

    Orbits() {
        for (int origin = 0; origin < 64; ++origin) {
            for (int v = 0; v < 64; ++v) {
                int u = origin ^ v;
                if (std::popcount(unsigned(u)) > 3) u ^= 127;
                int radius = std::popcount(unsigned(u));
                shells[origin][radius] |= bit(v);
                for (int j = 0; j < 7; ++j)
                    if (u & (1 << j)) incidence[origin][j][radius-1] |= bit(v);
            }
        }
    }

    static Word move(Word mask, int origin, const Row& order) {
        Word out = 0;
        while (mask) {
            const int v = take(mask) ^ origin;
            int label = 0;
            for (int j = 0; j < 6; ++j)
                label |= (((v >> order[j]) ^ (v >> order[6])) & 1) << j;
            out |= bit(label);
        }
        return out;
    }

    static Word best_order(Word mask, int origin, const Row& colors, Row& order, int start) {
        if (start == 7) return move(mask, origin, order);
        int end = start+1;
        while (end < 7 && colors[order[end]] == colors[order[start]]) ++end;
        Word best = cube;
        do {
            best = std::min(best, best_order(mask, origin, colors, order, end));
        } while (std::next_permutation(order.begin()+start, order.begin()+end));
        return best;
    }

    Word key(Word mask) const {
        if (mask == cube) return cube;
        int top = -1;
        Word eligible = 0;
        for (Word v = mask; v;) {
            const int p = take(v);
            const int score = 65*std::popcount(mask & shells[p][1]) +
                std::popcount(mask & shells[p][2]);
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
            for (int j = 0; j < 7; ++j) {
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

struct Cover {
    Orbits symmetry;
    std::unordered_set<Word> seen;
    std::set<Word> wanted;
    std::map<int,int> histogram;
    std::size_t spanning = 0;
    std::size_t transitions = 0;

    // Input lines are checked in their own coordinates, even if the
    // traversal will later see a different representative of the orbit.
    void read(const std::string& path) {
        std::ifstream file(path);
        std::string line;
        require(bool(std::getline(file,line)) && line.starts_with("rank "), "missing header");
        while (std::getline(file,line) && !line.starts_with("total ")) {
            std::istringstream words(line);
            std::string tag;
            int a, b, area;
            Word mask;
            require(bool(words >> tag >> a >> b >> area >> mask), "invalid support");
            require(tag == "candidate" && std::popcount(mask) == a && a >= b &&
                b >= cutoff && area == a*b, "wrong dimensions");
            Section section;
            require(section.reduce(mask), "nonspanning candidate");
            Family columns;
            for (int j = 0; j < b; ++j) {
                Word v;
                require(bool(words >> v) && !(v & ~mask), "invalid column");
                columns.push_back(std::min(v, mask ^ v));
            }
            std::string extra;
            require(!(words >> extra), "extra fields");
            std::sort(columns.begin(), columns.end());
            require(columns == section.tests(mask), "wrong column family");
            require(wanted.insert(symmetry.key(mask)).second, "repeated signed coordinate orbit");
        }
        require(line.starts_with("total ") && !std::getline(file,line), "missing or extra end");
        std::cout << "Census file: " << wanted.size() << " distinct orbits, all column families verified.\n";
    }

    // Each frontier contains all DISTINCT proper restrictions from the
    // previous section. Full intersections at a node are immaterial below
    // it; columns are recovered separately from the row basis.
    void check(Word mask, const Family& frontier) {
        ++transitions;
        const Word orbit = symmetry.key(mask);
        if (!seen.insert(orbit).second) return;
        Section section;
        if (!section.reduce(mask)) return;
        ++spanning;
        const int a = std::popcount(mask);
        const int b = static_cast<int>(section.tests(mask).size());
        if (a >= b && b >= cutoff) {
            require(wanted.erase(orbit) == 1, "uncovered support " + std::to_string(mask));
            ++histogram[b];
        }
        if (a == cutoff) return;
        Family cuts;
        for (Word v : frontier) {
            Word child = mask & v;
            if (child != mask && std::popcount(child) >= cutoff) cuts.push_back(child);
        }
        distinct(cuts);
        for (Word child : cuts) check(child, cuts);
    }

    void verify(const std::string& path) {
        read(path);
        Forms forms;
        forms.enumerate();
        std::cout << "F37: " << forms.considered << " coefficient shapes, " << forms.spanning
                  << " spanning shapes of size >= 14, " << forms.all.size() << " projective forms.\n";
        distinct(forms.all);
        std::cout << "Distinct domains: " << forms.all.size() << std::endl;
        check(cube, forms.all);
        require(wanted.empty(), "extra certificate orbit");
        std::cout << "Intersections checked before orbit reduction: " << transitions-1 << '\n';
        std::cout << "Spanning support orbits: " << spanning << '\n';
        for (auto [b, n] : histogram)
            std::cout << "Smaller side " << b << ": " << n << " candidate orbits\n";
    }
};
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 2, "usage: cover supports.txt");
        Cover{}.verify(argv[1]);
    } catch (const std::exception& e) {
        std::cerr << "Coverage check failed: " << e.what() << '\n';
        return 1;
    }
}
