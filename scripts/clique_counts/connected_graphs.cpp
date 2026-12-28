// The large members of Gamma(n) a second time, for the paper on clique counts,
// section B.3.
//
//     connected_graphs N NUM DEN > FILE
//
// Gamma(n) is the set of the numbers of cliques of the graphs on n vertices. The
// program writes the same lines as `exact_sets graphs N NUM DEN`: for each n from
// 2 to N the number n, the least integer t with t >= theta 2^n for theta =
// NUM/DEN, and all members of Gamma(n) from t on. It finds them in another way
// and shares no code with exact_sets.cpp. A log goes to the standard error.
//
// The cliques of a graph are the independent sets of its complement, and the
// number of independent sets of a graph is the product of the numbers for its
// connected components. So the program builds only connected graphs. Deleting a
// vertex at most halves the number of independent sets, and every connected graph
// with at least two vertices has a vertex whose removal leaves it connected. So
// every connected graph on m + 1 vertices with at least theta 2^(m+1) independent
// sets comes from a connected graph on m vertices with at least theta 2^m of them
// by adding a vertex with a nonempty set D of neighbours. The new independent sets
// are those that avoid D, with the new vertex added. One member of each
// isomorphism class is kept.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;

typedef uint32_t Set; // a set of vertices, one bit for each
typedef long long Count;
typedef array<uint64_t, 2> Form; // the lower triangle of the matrix, up to 16 vertices

const int MOST = 16;

static int first(Set s) { return __builtin_ctz(s); }

struct Hash {
  size_t operator()(const Form &f) const {
    uint64_t h = (f[0] ^ f[0] >> 29) * 0xbf58476d1ce4e5b9ull + f[1];
    h = (h ^ h >> 32) * 0x94d049bb133111ebull;
    return h ^ h >> 31;
  }
};

// ---- One graph ----

static int size_now;       // its number of vertices
static Set nb[MOST];       // the neighbours of each vertex
static vector<Count> independent; // the number of independent sets inside each set

static void load(const Form &f, int n) {
  size_now = n;
  for (int i = 0; i < n; i++) nb[i] = 0;
  for (int i = 0, bit = 0; i < n; i++)
    for (int j = 0; j < i; j++, bit++)
      if (f[bit >> 6] >> (bit & 63) & 1) nb[i] |= 1u << j, nb[j] |= 1u << i;
}

// An independent set inside s either misses the least vertex x of s, or contains
// it and no neighbour of x.
static void fill_table() {
  independent[0] = 1;
  for (Set s = 1; s < 1u << size_now; s++) {
    Set rest = s & (s - 1);
    independent[s] = independent[rest] + independent[rest & ~nb[first(s)]];
  }
}

// Vertices with the same neighbours, apart from each other. This is an
// equivalence relation, and any permutation inside a class is an automorphism.
static bool twins(int x, int y) { return !((nb[x] ^ nb[y]) & ~(1u << x | 1u << y)); }

// ---- A form for each isomorphism class ----

// A colouring gives each vertex the number of vertices with a smaller colour. The
// new colour of a vertex depends on its colour and on the colours of its
// neighbours. It is computed with 64-bit mixing. Two different situations with
// the same value would only make the colouring coarser.
typedef array<uint8_t, MOST> Colours;

static uint64_t mix(uint64_t x) {
  x = (x + 0x9e3779b97f4a7c15ull) * 0xbf58476d1ce4e5b9ull;
  x = (x ^ x >> 27) * 0x94d049bb133111ebull;
  return x ^ x >> 31;
}

static int refine(Colours &c) {
  static uint64_t table[MOST];
  static bool ready = false;
  if (!ready) {
    for (int i = 0; i < MOST; i++) table[i] = mix(i + 1);
    ready = true;
  }
  int n = size_now, kinds = 0;
  while (true) {
    array<pair<pair<int, uint64_t>, int>, MOST> key;
    for (int v = 0; v < n; v++) {
      uint64_t sum = 0;
      for (Set t = nb[v]; t; t &= t - 1) sum += table[c[first(t)]];
      key[v] = {{c[v], sum}, v};
    }
    sort(key.begin(), key.begin() + n);
    int found = 0, colour = 0;
    for (int i = 0; i < n; i++) {
      if (i == 0 || key[i].first != key[i - 1].first) found++, colour = i;
      c[key[i].second] = colour;
    }
    if (found == kinds) return kinds;
    kinds = found;
  }
}

static Form least;
static bool any_form;

// Refine the colouring. If two vertices have the same colour, give each vertex of
// one smallest class in turn a colour of its own. Of twins one is enough. When all
// colours differ, they are a new numbering of the vertices, and the form is the
// matrix in this numbering. So graphs with the same form are isomorphic.
static void search(Colours c) {
  int n = size_now;
  if (refine(c) == n) {
    Form f = {0, 0};
    for (int v = 0; v < n; v++)
      for (Set t = nb[v]; t; t &= t - 1) {
        int i = c[v], j = c[first(t)];
        if (j > i) continue;
        int bit = i * (i - 1) / 2 + j;
        f[bit >> 6] |= 1ull << (bit & 63);
      }
    if (!any_form || f < least) least = f, any_form = true;
    return;
  }
  int members[MOST] = {0}, best = -1;
  for (int v = 0; v < n; v++) members[c[v]]++;
  for (int i = 0; i < n; i++)
    if (members[i] > 1 && (best < 0 || members[i] < members[best])) best = i;
  vector<int> tried;
  for (int v = 0; v < n; v++) {
    if (c[v] != best) continue;
    if (any_of(tried.begin(), tried.end(), [&](int x) { return twins(x, v); })) continue;
    tried.push_back(v);
    Colours d = c;
    for (int w = 0; w < n; w++)
      if (w != v && c[w] == best) d[w] = best + 1;
    search(d);
  }
}

// ---- The new vertex ----

static Set earlier_twins[MOST];
static vector<Set> choices;

// List all nonempty sets D that at least `need` independent sets avoid. Of the
// vertices of a class of twins, D contains the first ones.
static void choose(Set D, int next, Count need) {
  Set all = (1u << size_now) - 1;
  for (int x = next; x < size_now; x++) {
    if (earlier_twins[x] & ~D) continue;
    Set E = D | 1u << x;
    if (independent[all & ~E] < need) continue;
    choices.push_back(E);
    choose(E, x + 1, need);
  }
}

int main(int argc, char **argv) {
  int N = argc == 4 ? atoi(argv[1]) : 0;
  Count num = argc == 4 ? atoll(argv[2]) : -1, den = argc == 4 ? atoll(argv[3]) : 0;
  if (N < 2 || N > MOST || num < 0 || num > den || den < 1) {
    fprintf(stderr, "usage: connected_graphs N NUM DEN, with 2 <= N <= %d and 0 <= NUM/DEN <= 1\n", MOST);
    return 2;
  }
  auto start = chrono::steady_clock::now();
  auto line = [&](int n) { return (Count)((((__int128)num << n) + den - 1) / den); };
  independent.resize(1u << (N - 1));

  // connected[m] are the numbers of independent sets, from line(m) on, of the
  // connected graphs on m vertices.
  vector<set<Count>> connected(N + 1);
  connected[1] = {2};
  vector<Form> classes{Form{0, 0}};
  for (int m = 1; m < N; m++) {
    unordered_set<Form, Hash> found;
    Count tried = 0;
    for (const Form &f : classes) {
      load(f, m);
      fill_table();
      Set all = (1u << m) - 1;
      Count total = independent[all];
      for (int y = 0; y < m; y++) {
        earlier_twins[y] = 0;
        for (int x = 0; x < y; x++)
          if (twins(x, y)) earlier_twins[y] |= 1u << x;
      }
      choices.clear();
      choose(0, 0, max(1LL, line(m + 1) - total));
      tried += choices.size();
      for (Set D : choices) connected[m + 1].insert(total + independent[all & ~D]);
      if (m + 1 == N) continue; // the last classes are not needed
      size_now = m + 1;
      nb[m] = 0;
      for (Set D : choices) {
        for (int x = 0; x < m; x++) nb[x] = (nb[x] & all) | (D >> x & 1) << m;
        nb[m] = D;
        any_form = false;
        search(Colours{});
        found.insert(least);
      }
    }
    classes.assign(found.begin(), found.end());
    fprintf(stderr, "connected graphs, n = %d, from %lld on: %zu values, %lld extensions", m + 1, line(m + 1),
            connected[m + 1].size(), tried);
    if (m + 1 < N) fprintf(stderr, ", %zu classes", classes.size());
    fprintf(stderr, " [%.1f s]\n", chrono::duration<double>(chrono::steady_clock::now() - start).count());
  }

  // All graphs. Take away a component on j vertices. If the whole graph has at
  // least theta 2^n independent sets, then the component has at least theta 2^j
  // and the rest at least theta 2^(n-j).
  vector<set<Count>> graphs(N + 1);
  graphs[0] = {1};
  for (int n = 1; n <= N; n++) {
    for (int j = 1; j <= n; j++)
      for (Count x : connected[j])
        for (Count y : graphs[n - j])
          if (x * y >= line(n)) graphs[n].insert(x * y);
    if (n == 1) continue;
    printf("%d %lld", n, line(n));
    for (Count k : graphs[n]) printf(" %lld", k);
    printf("\n");
  }
}
