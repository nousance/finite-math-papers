// A search that covers all numbers of points at once, for the paper on clique
// counts, section B.4. Second program.
//
//     order_search_second K0 N0
//     order_search_second -scan N0 LOW HIGH
//
// It answers the same question as order_search.cpp and works in another way:
//
//   - The core points are the bits of a word of 64 bits. Each point x of W has
//     its set N(x) of core points.
//   - A new point first gets its set N(x) and then its relations to the old
//     points, which are tested pair by pair. Let y be an old point.
//       Both upper: y < x needs N(y) inside N(x), and x < y the converse.
//       Both lower: y < x needs N(x) inside N(y), and x < y the converse.
//       One lower and one upper: the lower one can only be below the upper one,
//       and it has to be if N(x) and N(y) have a common point.
//     Then it tests that the relation on W is transitive.
//   - The core is a largest antichain, so d(S) >= |S| for every antichain S.
//     Systems without this property are left out, and the second bound of
//     Lemma B.8 is used.
//   - The points of W are ordered by d_x and, for equal d_x, lower points come
//     first. The search goes through the sequences of these pairs and keeps the
//     partial systems of one sequence at a time.
//   - It makes no use of duality.
//
// All sums are integer multiples of 2^(-60) and exact.

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <vector>
using namespace std;

typedef unsigned long long Core;
typedef unsigned __int128 Sum;
static const int UNIT = 60; // every d(S) has to be at most this

struct Point {
  int upper;
  Core N;
  unsigned below; // the points of W below this one
};

struct System {
  vector<Point> points;
  int core = 0; // the number of core points in use
};

static int w, delta; // the number of points of W and the number delta
static Sum tau;
static long long complete, partial, found;
static int fewest;

static void too_large() {
  fprintf(stderr, "a number d(S) is greater than %d\n", UNIT);
  exit(4);
}

// List the pairs (|S|, d(S)) for all antichains S. Return false if d(S) < |S|
// for one of them.
static bool antichains(const vector<Point> &p, vector<pair<int, int>> &list) {
  int n = p.size();
  vector<unsigned> free(n, 0); // the points incomparable to a given point
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      if (j != i && !(p[i].below >> j & 1) && !(p[j].below >> i & 1)) free[i] |= 1u << j;
  list.clear();
  for (unsigned S = 0; S < 1u << n; S++) {
    bool antichain = true;
    Core N = 0;
    for (int i = 0; i < n && antichain; i++)
      if (S >> i & 1) {
        if (S & ~(1u << i) & ~free[i]) antichain = false;
        N |= p[i].N;
      }
    if (!antichain) continue;
    int size = __builtin_popcount(S), d = __builtin_popcountll(N);
    if (d > UNIT) too_large();
    if (d < size) return false;
    list.push_back({size, d});
  }
  return true;
}

static Sum total(const vector<pair<int, int>> &list) {
  Sum sum = 0;
  for (auto &a : list) sum += (Sum)1 << (UNIT - a.second);
  return sum;
}

// The least description of a system over all orders of W in which the pairs
// (d, side) stay in place.
static vector<unsigned char> description(const System &s) {
  int n = s.points.size();
  auto kind = [&](int i) { return 2 * __builtin_popcountll(s.points[i].N) + s.points[i].upper; };
  vector<int> order(n);
  for (int i = 0; i < n; i++) order[i] = i;
  vector<pair<int, int>> runs;
  for (int i = 0, j; i < n; i = j) {
    for (j = i; j < n && kind(j) == kind(i);) j++;
    runs.push_back({i, j});
  }
  vector<unsigned char> best;
  while (true) {
    vector<unsigned char> text;
    for (int i = 0; i < n; i++) {
      unsigned below = 0;
      for (int j = 0; j < n; j++)
        if (s.points[order[i]].below >> order[j] & 1) below |= 1u << j;
      text.push_back(below);
    }
    vector<unsigned char> types(s.core, 0);
    for (int c = 0; c < s.core; c++)
      for (int i = 0; i < n; i++)
        if (s.points[order[i]].N >> c & 1) types[c] |= 1u << i;
    sort(types.begin(), types.end());
    text.insert(text.end(), types.begin(), types.end());
    if (best.empty() || text < best) best = text;
    size_t r = 0;
    while (r < runs.size() && !next_permutation(order.begin() + runs[r].first, order.begin() + runs[r].second)) r++;
    if (r == runs.size()) return best;
  }
}

// Add a point x with d_x = d on the given side in all possible ways.
static void extend(const System &s, int d, int upper, set<vector<unsigned char>> &seen, vector<System> &out) {
  int n = s.points.size();
  // Core points in the same sets N(y) are interchangeable. Group them.
  vector<pair<int, int>> typed;
  for (int c = 0; c < s.core; c++) {
    int T = 0;
    for (int i = 0; i < n; i++)
      if (s.points[i].N >> c & 1) T |= 1 << i;
    typed.push_back({T, c});
  }
  sort(typed.begin(), typed.end());
  vector<vector<int>> groups;
  for (size_t i = 0; i < typed.size(); i++) {
    if (i == 0 || typed[i].first != typed[i - 1].first) groups.push_back({});
    groups.back().push_back(typed[i].second);
  }
  vector<pair<int, int>> list;
  vector<int> take(groups.size(), 0); // how many points of each group are in N(x)
  while (true) {
    int sum = 0;
    for (int t : take) sum += t;
    if (sum <= d) {
      int fresh = d - sum;
      if (s.core + fresh > 63) too_large();
      Core N = 0;
      for (size_t j = 0; j < groups.size(); j++)
        for (int a = 0; a < take[j]; a++) N |= 1ull << groups[j][a];
      for (int a = 0; a < fresh; a++) N |= 1ull << (s.core + a);
      // relation[i] is 0 if y = i and x are incomparable, 1 if y < x, 2 if x < y
      vector<unsigned> possible(n);
      for (int i = 0; i < n; i++) {
        const Point &y = s.points[i];
        bool y_in_x = !(y.N & ~N), x_in_y = !(N & ~y.N), meet = y.N & N;
        if (y.upper && upper) possible[i] = 1 | y_in_x << 1 | x_in_y << 2;
        else if (!y.upper && !upper) possible[i] = 1 | x_in_y << 1 | y_in_x << 2;
        else if (upper) possible[i] = (meet ? 0 : 1) | 1 << 1;
        else possible[i] = (meet ? 0 : 1) | 1 << 2;
      }
      vector<int> relation(n, 0);
      while (true) {
        bool good = true;
        for (int i = 0; i < n; i++)
          if (!(possible[i] >> relation[i] & 1)) good = false;
        if (good) {
          System t = s;
          t.core += fresh;
          Point x = {upper, N, 0};
          for (int i = 0; i < n; i++) {
            if (relation[i] == 1) x.below |= 1u << i;
            if (relation[i] == 2) t.points[i].below |= 1u << n;
          }
          t.points.push_back(x);
          for (int a = 0; a <= n; a++)
            for (int b = 0; b <= n; b++)
              if (t.points[a].below >> b & 1 && t.points[b].below & ~t.points[a].below) good = false;
          if (good && antichains(t.points, list)) {
            if (n + 1 < w) {
              if (seen.insert(description(t)).second) out.push_back(t);
            } else {
              complete++;
              if (total(list) == tau) {
                found++;
                int number = t.core + w + delta;
                if (fewest < 0 || number < fewest) fewest = number;
              }
            }
          }
        }
        int i = 0;
        while (i < n && relation[i] == 2) relation[i++] = 0;
        if (i == n) break;
        relation[i]++;
      }
    }
    size_t j = 0;
    while (j < take.size() && take[j] == (int)groups[j].size()) take[j++] = 0;
    if (j == take.size()) break;
    take[j]++;
  }
}

// `level` has all partial systems on s points for one sequence of pairs (d, side),
// and (d0, side0) is the last pair.
static void search(const vector<System> &level, int s, int d0, int side0) {
  partial += level.size();
  vector<vector<pair<int, int>>> list(level.size());
  vector<Sum> missing(level.size());
  vector<char> open(level.size());
  for (size_t i = 0; i < level.size(); i++) {
    antichains(level[i].points, list[i]);
    Sum sigma = total(list[i]);
    open[i] = sigma < tau;
    if (open[i]) missing[i] = tau - sigma;
  }
  long long binomial[9] = {1};
  for (int j = 1; j <= w - s; j++) binomial[j] = binomial[j - 1] * (w - s - j + 1) / j;
  for (int d = d0;; d++) {
    if (d > UNIT) too_large();
    vector<size_t> active;
    for (size_t i = 0; i < level.size(); i++) {
      if (!open[i]) continue;
      Sum bound = 0; // the second bound of Lemma B.8. It decreases in d.
      for (auto &[size, dS] : list[i])
        for (int j = 1; j <= w - s; j++) bound += (Sum)binomial[j] << (UNIT - max({size + j, dS, d}));
      if (bound >= missing[i]) active.push_back(i);
      else open[i] = 0;
    }
    if (active.empty()) return;
    for (int side = d == d0 ? side0 : 0; side < 2; side++) {
      set<vector<unsigned char>> seen;
      vector<System> next;
      for (size_t i : active) extend(level[i], d, side, seen, next);
      if (!next.empty()) search(next, s + 1, d, side);
    }
  }
}

static int solve(long long K0, int N0, bool silent) {
  if (N0 > UNIT) {
    fprintf(stderr, "N0 can be at most %d\n", UNIT);
    exit(4);
  }
  auto start = chrono::steady_clock::now();
  int best = -1;
  for (delta = 0; delta <= N0; delta++) {
    // The system without points, for w = 0. It has only the empty antichain.
    if ((Sum)K0 << delta == (Sum)1 << N0) best = delta;
    for (w = 1; w <= 8; w++) {
      // (4/3)^w 2^delta <= 2^N0 / K0, in integers
      Sum left = (Sum)K0 << delta, right = (Sum)1 << N0;
      for (int i = 0; i < w; i++) left *= 4, right *= 3;
      if (left > right) break;
      if (w == 8) {
        fprintf(stderr, "8 points outside the core are possible\n");
        exit(4);
      }
      tau = (Sum)K0 << (w + delta) << (UNIT - N0);
      if (tau <= (Sum)1 << UNIT) continue; // the empty set alone gives 1
      complete = partial = found = 0;
      fewest = -1;
      search({System()}, 0, 1, 0);
      if (!silent)
        printf("w = %d, delta = %d: %lld systems, %lld partial systems, %lld complete ones [%.1f s]\n", w, delta, found, partial, complete,
               chrono::duration<double>(chrono::steady_clock::now() - start).count());
      fflush(stdout);
      if (fewest >= 0 && (best < 0 || fewest < best)) best = fewest;
    }
  }
  return best;
}

int main(int argc, char **argv) {
  if (argc == 5 && !strcmp(argv[1], "-scan")) {
    for (long long K0 = atoll(argv[3]) | 1; K0 <= atoll(argv[4]); K0 += 2)
      printf("%lld %d\n", K0, solve(K0, atoi(argv[2]), true));
    return 0;
  }
  if (argc != 3) {
    fprintf(stderr, "usage: order_search_second K0 N0, or order_search_second -scan N0 LOW HIGH\n");
    return 2;
  }
  long long K0 = atoll(argv[1]);
  int N0 = atoi(argv[2]), best = solve(K0, N0, false);
  if (best < 0) printf("no system: 2^i %lld is not in T(%d + i) for any i >= 0\n", K0, N0);
  else printf("2^i %lld is in T(%d + i) exactly for %d + i >= %d\n", K0, N0, N0, max(best, N0));
}
