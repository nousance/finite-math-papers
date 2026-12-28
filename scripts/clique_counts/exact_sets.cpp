// The large members of T_0(n) and Gamma(n), for the paper on clique counts,
// section B.3.
//
//     exact_sets orders|graphs N NUM DEN > FILE
//
// T_0(n) is the set of the numbers of antichains of the orders on n points, and
// Gamma(n) the set of the numbers of cliques of the graphs on n vertices. Put
// theta = NUM/DEN. For each n from 2 to N the program writes one line
//
//     n t k_1 k_2 ...
//
// where t is the least integer with t >= theta 2^n and k_1 < k_2 < ... are all
// members of T_0(n), or of Gamma(n), that are at least t. A log goes to the
// standard error.
//
// Deleting a point at most halves the number of antichains. So every order on
// n + 1 points with at least theta 2^(n+1) antichains comes from an order on n
// points with at least theta 2^n antichains by adding a maximal point. If D is
// the set of the points below the new point, then the new antichains are those
// that avoid D, with the new point added. For graphs the program counts sets of
// pairwise nonadjacent vertices, which are the cliques of the complement, and D
// is any set of neighbours. One member of each isomorphism class is kept.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;

typedef uint32_t Set; // a set of points, one bit for each
typedef long long Count;

static bool orders; // orders or graphs

// In an order, below[x] and above[x] are the points below and above x. In a
// graph both are the neighbours of x.
struct Object {
  int n;
  Set below[30], above[30];
};

static int size(Set s) { return __builtin_popcount(s); }
static int first(Set s) { return __builtin_ctz(s); }

// ---- The number of antichains inside a set of points ----

static Set related[30]; // the points comparable to x, or its neighbours

static Count antichains(Set s) {
  int best = -1, degree = 0;
  for (Set t = s; t; t &= t - 1) {
    int x = first(t), d = size(related[x] & s);
    if (d > degree) degree = d, best = x;
  }
  if (degree == 0) return 1LL << size(s);
  if (degree == 1) { // pairs of related points and single points
    Count product = 1;
    while (s) {
      Set x = s & -s, y = related[first(s)] & s;
      product *= y ? 3 : 2;
      s &= ~(x | y);
    }
    return product;
  }
  Set rest = s & ~(1u << best);
  return antichains(rest) + antichains(rest & ~related[best]);
}

// ---- Canonical forms ----

// The relation after a renaming of the points, as the lower triangle of its
// matrix. So objects with the same form are isomorphic. If two isomorphic
// objects had different forms, this would cost time and change no result.
typedef array<uint64_t, 7> Form;

struct Hash {
  size_t operator()(const Form &f) const {
    uint64_t h = 0x9E3779B97F4A7C15ull;
    for (uint64_t x : f) h ^= x, h *= 0xff51afd7ed558ccdull, h ^= h >> 32;
    return h;
  }
};

static const Object *object;
static Form least;
static bool any_form;

// Does the exchange of x and y leave the object unchanged?
static bool twins(int x, int y) {
  Set others = ~(1u << x | 1u << y);
  return !((object->below[x] ^ object->below[y]) & others) &&
         !((object->above[x] ^ object->above[y]) & others) &&
         (object->below[x] >> y & 1) == (object->below[y] >> x & 1);
}

// Split the cells until any two points of one cell have equally many points
// below them and above them in every cell.
static void refine(vector<Set> &cells) {
  for (size_t j = 0; j < cells.size();) {
    Set other = cells[j];
    bool split = false;
    for (size_t i = 0; i < cells.size() && !split; i++) {
      if (size(cells[i]) == 1) continue;
      map<int, Set> parts;
      for (Set t = cells[i]; t; t &= t - 1) {
        int x = first(t);
        parts[64 * size(object->below[x] & other) + size(object->above[x] & other)] |= 1u << x;
      }
      if (parts.size() == 1) continue;
      vector<Set> next(cells.begin(), cells.begin() + i);
      for (auto &part : parts) next.push_back(part.second);
      next.insert(next.end(), cells.begin() + i + 1, cells.end());
      cells.swap(next);
      split = true;
    }
    j = split ? 0 : j + 1;
  }
}

// Every cell is a single point. Compare the form that belongs to this order of
// the points with the least one so far.
static void compare(const vector<Set> &cells) {
  int place[30];
  for (int i = 0; i < object->n; i++) place[first(cells[i])] = i;
  Form f;
  f.fill(0);
  for (int i = 0; i < object->n; i++)
    for (Set t = object->below[first(cells[i])]; t; t &= t - 1) {
      int j = place[first(t)];
      if (j < i) {
        int bit = i * (i - 1) / 2 + j;
        f[bit >> 6] |= 1ull << (bit & 63);
      } else if (orders) {
        fprintf(stderr, "a point stands before a point below it\n");
        exit(1);
      }
    }
  if (!any_form || f < least) least = f, any_form = true;
}

// Try each point of the smallest cell with more than one point as the first
// point of that cell. Of points that are twins one is enough.
static void search(vector<Set> cells) {
  refine(cells);
  int c = -1;
  for (int i = 0; i < (int)cells.size(); i++)
    if (size(cells[i]) > 1 && (c < 0 || size(cells[i]) < size(cells[c]))) c = i;
  if (c < 0) return compare(cells);
  vector<int> tried;
  for (Set t = cells[c]; t; t &= t - 1) {
    int x = first(t);
    if (any_of(tried.begin(), tried.end(), [&](int y) { return twins(x, y); })) continue;
    tried.push_back(x);
    vector<Set> next(cells.begin(), cells.begin() + c);
    next.push_back(1u << x);
    next.push_back(cells[c] & ~(1u << x));
    next.insert(next.end(), cells.begin() + c + 1, cells.end());
    search(next);
  }
}

static Form canonical(const Object &g) {
  object = &g;
  any_form = false;
  // The first cells stand in the order of the number of points below. So in the
  // form of an order each point comes after the points below it.
  map<int, Set> parts;
  for (int x = 0; x < g.n; x++) parts[64 * size(g.below[x]) + size(g.above[x])] |= 1u << x;
  vector<Set> cells;
  for (auto &part : parts) cells.push_back(part.second);
  search(cells);
  return least;
}

static Object rebuild(const Form &f, int n) {
  Object g;
  memset(&g, 0, sizeof g);
  g.n = n;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) {
      int bit = i * (i - 1) / 2 + j;
      if (!(f[bit >> 6] >> (bit & 63) & 1)) continue;
      g.below[i] |= 1u << j;
      g.above[j] |= 1u << i;
      if (!orders) g.below[j] |= 1u << i, g.above[i] |= 1u << j;
    }
  return g;
}

// ---- The new point ----

static Set all, earlier_twins[30];
static Count need;
static vector<pair<Set, Count>> choices;

// List all sets D for the new point such that at least `need` antichains avoid
// D, with their number. If x and y are twins and x < y, then only sets D are
// listed that contain y only together with x.
static void choose(Set D, int last, Count avoiding) {
  choices.push_back({D, avoiding});
  for (int x = last + 1; x < object->n; x++) {
    if (orders && object->below[x] & ~D) continue; // D has to be a down-set
    if (earlier_twins[x] & ~D) continue;
    Count a = antichains(all & ~D & ~(1u << x));
    if (a >= need) choose(D | 1u << x, x, a);
  }
}

int main(int argc, char **argv) {
  if (argc != 5 || (strcmp(argv[1], "orders") && strcmp(argv[1], "graphs"))) {
    fprintf(stderr, "usage: exact_sets orders|graphs N NUM DEN\n");
    return 2;
  }
  orders = !strcmp(argv[1], "orders");
  int N = atoi(argv[2]);
  Count num = atoll(argv[3]), den = atoll(argv[4]);
  auto start = chrono::steady_clock::now();
  Object point;
  memset(&point, 0, sizeof point);
  point.n = 1;
  vector<Form> classes{canonical(point)};
  for (int n = 1; n < N; n++) {
    Count t = (Count)((((__int128)num << (n + 1)) + den - 1) / den);
    set<Count> values;
    unordered_set<Form, Hash> next;
    Count tried = 0;
    all = (1u << n) - 1;
    for (const Form &f : classes) {
      Object g = rebuild(f, n);
      object = &g;
      for (int x = 0; x < n; x++) related[x] = g.below[x] | g.above[x];
      Count total = antichains(all);
      need = max(1LL, t - total);
      if (need > total) continue;
      for (int y = 0; y < n; y++) {
        earlier_twins[y] = 0;
        for (int x = 0; x < y; x++)
          if (twins(x, y)) earlier_twins[y] |= 1u << x;
      }
      choices.clear();
      choose(0, -1, total);
      tried += choices.size();
      for (auto &[D, avoiding] : choices) {
        values.insert(total + avoiding);
        if (n + 1 == N) continue; // the last classes are not needed
        Object h = g;
        h.n = n + 1;
        h.below[n] = D;
        h.above[n] = orders ? 0 : D;
        for (Set s = D; s; s &= s - 1) {
          h.above[first(s)] |= 1u << n;
          if (!orders) h.below[first(s)] |= 1u << n;
        }
        next.insert(canonical(h));
      }
    }
    classes.assign(next.begin(), next.end());
    printf("%d %lld", n + 1, t);
    for (Count k : values) printf(" %lld", k);
    printf("\n");
    fflush(stdout);
    fprintf(stderr, "%s, n = %d, from %lld on: %zu values, %lld extensions", argv[1], n + 1, t, values.size(), tried);
    if (n + 1 < N) fprintf(stderr, ", %zu classes", classes.size());
    fprintf(stderr, " [%.1f s]\n", chrono::duration<double>(chrono::steady_clock::now() - start).count());
  }
}
