// Upper certificates for the ternary product through rank six.
// GNU or Clang C++20. Compile with assertions enabled. No external libraries.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

#ifdef NDEBUG
#error "Run with assertions enabled."
#endif

namespace {
constexpr int D = 6;
constexpr int N = 364;  // One from each nonzero pair +/- in six coordinates.
using Row = std::array<int, D>;
using Word = std::uint64_t;
struct Bits {
    std::array<Word, (N+63)/64> a{};
    void add(int i) { a[i/64] |= Word(1)<<(i%64); }
    bool has(int i) const { return (a[i/64]>>(i%64))&1; }
    int size() const {
        int s = 0;
        for (Word w : a) s += std::popcount(w);
        return s;
    }
    Bits operator&(const Bits& b) const {
        Bits c;
        for (std::size_t i=0; i<a.size(); ++i) c.a[i] = a[i]&b.a[i];
        return c;
    }
};

struct Test {
    Row x;
    int den;
    Bits allowed;
    int size;
};

struct Cover {
    int r, n = 1, goal, cutoff = 1;
    Word fractions = 0, nodes = 0, selected = 0;
    std::vector<Row> grid;
    std::vector<Test> seeds, tests;
    std::set<std::pair<int, int>> sizes;

    Cover(int dim, int target) : r(dim), goal(target) {
        for (int i = 0; i < r; ++i) n *= 3;
        n = (n-1)/2;
        while ((2*cutoff+1)*(2*cutoff+1)<goal) ++cutoff;
        assert(n<=N);
        for (int i = 1; i <= n; ++i) {
            Row y{};
            int t = i;
            for (int j = r-1; j >= 0; --j) {
                y[j] = (t+1)%3-1;
                t = (t-y[j])/3;
            }
            assert(t==0);
            grid.push_back(y);
        }
        if ((2*r+1)*(2*n+1)>=goal) {
            assert((2*r+1)*(2*n+1)==goal);
            sizes.insert({2*r+1,2*n+1});
        }
    }

    // Every ternary minor through order 6 has absolute value <=216.
    bool spans(Bits c) const {
        std::array<Row,D> pivots{};
        int k=0;
        for(int i=n-1;i>=0;--i) {
            if(!c.has(i)) continue;
            Row x=grid[i];
            for(int j=r-1;j>=0;--j) {
                if(!x[j]) continue;
                if(!pivots[j][j]) {
                    pivots[j]=x;
                    if (++k==r) return true;
                    break;
                }
                const int last=x[j];
                for(int a=0;a<j;++a)
                    x[a]=(x[a]*pivots[j][j]-last*pivots[j][a])%257;
            }
        }
        return false;
    }

    Bits valid(const Row& x, int den) const {
        Bits c;
        for (int i = 0; i < n; ++i) {
            int dot = 0;
            for (int j = 0; j < D; ++j) dot += x[j]*grid[i][j];
            if (!dot || std::abs(dot)==den) c.add(i);
        }
        return c;
    }

    // For sorted absolute coordinates it suffices to count before storing
    // the mask. The early exit only uses the number of untested labels.
    void fraction(const Row& x, int den) {
        ++fractions;
        int g = den;
        for (int i = 0; i < r; ++i) g=std::gcd(g,x[i]);
        if (g!=1) return;
        // If a nontrivial multiple has distance sum below 1 from the
        // integer grid, every accepted column lies in a real hyperplane.
        for (int k=1; k<=den/2; ++k) {
            int dist=0;
            for (int u:x) {
                int z=u*k%den;
                dist+=std::min(z,den-z);
            }
            if (dist<den) return;
        }
        int t = 0;
        for (int i = 0; i < n; ++i) {
            if (t+n-i < cutoff) return;
            int dot = 0;
            for (int j = 0; j < D; ++j) dot += x[j]*grid[i][j];
            t += (!dot || std::abs(dot)==den);
        }
        if (t<cutoff || t==n) return; // All-input tests are the units.
        Bits c = valid(x,den);
        if (!spans(c)) return;
        assert(t==c.size());
        seeds.push_back({x,den,c,t});
        Row perm=x;
        do {
            for (int signs=0; signs<(1<<r); ++signs) {
                Row y=perm;
                bool seen=false, canonical=true;
                for (int j=0; j<r; ++j) {
                    if ((signs>>j)&1) {
                        if (!y[j] || !seen) canonical=false;
                        y[j]=-y[j];
                    }
                    if (y[j]) seen=true;
                }
                if (!canonical) continue;
                Bits allowed=valid(y,den);
                assert(allowed.size()==t);
                tests.push_back({y,den,allowed,t});
            }
        } while (std::next_permutation(perm.begin(),perm.begin()+r));
    }

    // Fixing the other inputs gives at most one successful pair if
    // all nine pair sums differ modulo den. This is too few columns.
    bool pair_ok(int u,int v,int den) const {
        for (int a=-2;a<=2;++a)
            for (int b=-2;b<=2;++b)
                if ((a||b) && (a*u+b*v)%den==0) return true;
        return false;
    }

    void generate(Row& x,int k,int least,int den) {
        if (k==r) {
            fraction(x,den);
            return;
        }
        for (int v=least; v<=den; ++v) {
            bool ok=true;
            for (int j=0; j<k && ok; ++j) ok=pair_ok(v,x[j],den);
            if (!ok) continue;
            x.at(k)=v;
            generate(x,k+1,v,den);
        }
    }

    bool together(const Test& u, const Test& v) const {
        // Replacing two members of the maximum-volume row basis.
        for (int i=0; i<r; ++i)
            for (int j=i+1; j<r; ++j)
                if (std::abs(u.x[i]*v.x[j]-u.x[j]*v.x[i])>u.den*v.den)
                    return false;
        return true;
    }

    // Include tests in increasing index order. At a prefix, all children
    // keep a subset of cols. Every selected test must accept that subset.
    void search(const Bits& cols,int chosen,const std::vector<int>& available) {
        ++nodes;
        const int c=cols.size();
        assert(c>=cutoff);
        if (2*c+1<=(2*n+1)/3 && !spans(cols)) return;
        int degree[N+1]{};
        std::vector<int> options;
        options.reserve(available.size());
        for (int id:available) {
            int d=(cols&tests[id].allowed).size();
            if (d==c) {
                // Every descendant can use it. Ignore all pair constraints
                // involving this row, which can only enlarge the search.
                ++chosen;
            } else if (d>=cutoff) {
                ++degree[d];
                options.push_back(id);
            }
        }
        const int a=2*chosen+1, b=2*c+1;
        if (a*b>=goal) {
            assert(spans(cols));
            if (a*b>goal) {
                std::cerr << "Larger valid example at rank " << r << " "
                          << a << "x" << b << std::endl;
                std::abort();
            }
            sizes.insert(std::minmax(a,b));
        }
        if (chosen>=c || (a+2*int(options.size()))*b<goal) return;
        int possible=chosen;
        bool branch=false;
        for (int d=c-1; d>=cutoff; --d) {
            possible+=degree[d];
            if ((2*possible+1)*(2*d+1)>=goal && possible>chosen) {
                branch=true;
                break;
            }
        }
        if (!branch) return;
        std::vector<int> children;
        for (std::size_t j=0; j<options.size(); ++j) {
            if ((a+2*int(options.size()-j))*b<goal) break;
            const Test& x=tests[options[j]];
            Bits next=cols&x.allowed;
            int nc=next.size();
            if ((a+2*int(options.size()-j))*(2*nc+1)<goal) continue;
            children.clear();
            for (std::size_t k=j+1; k<options.size(); ++k) {
                const Test& y=tests[options[k]];
                if ((next&y.allowed).size()>=cutoff && together(x,y))
                    children.push_back(options[k]);
            }
            if ((a+2+2*int(children.size()))*(2*nc+1)>=goal) {
                search(next,chosen+1,children);
            }
        }
    }

    void run() {
        int pow=1;
        for (int i=0;i<r;++i) pow*=r;
        Row x{};
        assert((2*cutoff+1)*9>2*n+1);
        // Cramer's rule on a ternary basis and Hadamard's inequality.
        for (int den=1;den*den<=pow;++den) generate(x,0,0,den);
        std::cout << "rank " << r << " fractions " << fractions << " seed types "
                  << seeds.size() << " tests " << tests.size() << std::endl;
        std::sort(tests.begin(),tests.end(),[](const auto& a,const auto& b){
            if (a.size!=b.size) return a.size>b.size;
            if (a.den!=b.den) return a.den<b.den;
            return a.x<b.x;
        });
        int number=0;
        for (const auto& z:seeds) {
            ++number;
            std::vector<int> avail;
            for (int i=0; i<int(tests.size()); ++i) {
                const Test& y=tests[i];
                if (y.size<z.size) break;
                if ((y.x!=z.x || y.den!=z.den) &&
                    (y.allowed&z.allowed).size()>=cutoff && together(y,z))
                    avail.push_back(i);
            }
            // The rarer test can be moved first by permuting the basis
            // and changing its signs, with no effect on the size condition.
            search(z.allowed,r+1,avail);
            selected+=avail.size();
            if (r==D && number%100==0)
                std::cerr << "Processed " << number << " seeds.\n";
        }
        std::cout << "rank " << r << " directed extensions " << selected << " nodes "
                  << nodes << " max " << goal << " sizes";
        for (auto [a,b]:sizes) std::cout << " " << a << "x" << b;
        std::cout << std::endl;
        assert(!sizes.empty());
    }
};
}  // namespace

int main() {
    const int candidate[D] = {9,49,195,729,2673,9477};
    for (int r=1;r<=D;++r) Cover(r,candidate[r-1]).run();
}
