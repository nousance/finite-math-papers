// A search that covers all numbers of points at once, for the paper on clique
// counts, section B.4. First program. The second is order_search_second.cpp.
//
//     order_search K0 N0                  one pair, with a log
//     order_search -scan N0 LOW HIGH      all odd K0 from LOW to HIGH
//
// Is there an integer i >= 0 such that 2^i K0 is the number of open sets of a
// topology on N0 + i points? By Proposition B.7 this is so if and only if there
// are an integer delta >= 0 and a system on w points with
//
//     sum_S 2^(-d(S)) = tau,  tau = 2^(w + delta - N0) K0,
//     (4/3)^w 2^delta <= 2^N0 / K0,
//
// where S runs through the antichains of the system. The program lists all such
// systems. The least number N0 + i of points is the greater one of N0 and of
// w + delta + (number of core points that are comparable to a point of W). The
// scan prints K0 and the least number of the second kind, or -1 if there is none.
//
// The points of W are placed in the order d_1 <= d_2 <= ..., with the first bound
// of Lemma B.8. A core point is described by its type, the set of the points of W
// that it is comparable to, and the program only stores how many core points have
// a given type. For a type T the rules for a system say:
//
//     if p in T is upper and p < q, then q is in T,
//     if p in T is lower and q < p, then q is in T,
//     if p in T is lower and q in T is upper, then p < q.
//
// By duality the first point is upper. Two partial systems are identified only if
// they agree after a renaming of the points. All sums are exact.

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

typedef unsigned __int128 Sum; // an integer multiple of 2^(-UNIT)
static const int UNIT = 118;   // every d(S) has to be at most this
static const int MOST = 7;     // the greatest number of points of W

static Sum power(int d) { // 2^(-d)
  if (d > UNIT) {
    fprintf(stderr, "a number d(S) is greater than %d\n", UNIT);
    exit(3);
  }
  return (Sum)1 << (UNIT - d);
}

struct System {
  int points = 0;
  int upper[MOST], below[MOST], above[MOST], d[MOST]; // for each point of W
  vector<pair<int, int>> types; // (T, number of core points of type T)
};

struct Antichain {
  int set, d;
};

static vector<Antichain> antichains(const System &s) {
  vector<Antichain> list;
  for (int S = 0; S < 1 << s.points; S++) {
    bool good = true;
    for (int p = 0; p < s.points; p++)
      if (S >> p & 1 && (s.below[p] | s.above[p]) & S) good = false;
    if (!good) continue;
    int d = 0;
    for (auto &[T, number] : s.types)
      if (T & S) d += number;
    list.push_back({S, d});
  }
  return list;
}

// The least description of a system over all orders of its points that go by
// (d, side, number of points below, number of points above).
static string description(const System &s) {
  int n = s.points;
  auto key = [&](int p) {
    return ((s.d[p] * 2 + s.upper[p]) * 16 + __builtin_popcount(s.below[p])) * 16 + __builtin_popcount(s.above[p]);
  };
  vector<int> order(n);
  for (int i = 0; i < n; i++) order[i] = i;
  sort(order.begin(), order.end(), [&](int p, int q) { return make_pair(key(p), p) < make_pair(key(q), q); });
  vector<pair<int, int>> runs; // the runs of points with equal keys
  for (int i = 0, j; i < n; i = j) {
    for (j = i; j < n && key(order[j]) == key(order[i]);) j++;
    runs.push_back({i, j});
  }
  string best;
  while (true) {
    int place[MOST];
    for (int i = 0; i < n; i++) place[order[i]] = i;
    auto renamed = [&](int S) {
      int R = 0;
      for (; S; S &= S - 1) R |= 1 << place[__builtin_ctz(S)];
      return R;
    };
    string text;
    for (int p : order) {
      text.push_back((char)s.d[p]);
      text.push_back((char)s.upper[p]);
      text.push_back((char)renamed(s.below[p]));
    }
    vector<pair<int, int>> types;
    for (auto &[T, number] : s.types) types.push_back({renamed(T), number});
    sort(types.begin(), types.end());
    for (auto &[T, number] : types) {
      text.push_back((char)T);
      text.push_back((char)number);
    }
    if (best.empty() || text < best) best = text;
    // The next order. A run that has had all its orders starts again.
    int r = (int)runs.size() - 1;
    while (r >= 0 && !next_permutation(order.begin() + runs[r].first, order.begin() + runs[r].second)) r--;
    if (r < 0) return best;
  }
}

// The present pair (w, delta) with its value tau, and what was found for it.
static int w, delta;
static Sum tau;
static long long found, partial, choices;
static int fewest; // the least number of points of a system found, or -1
static bool silent;
static vector<unordered_set<string>> seen;

static void report(const System &s) {
  int core = 0;
  for (auto &type : s.types) core += type.second;
  int n = core + w + delta;
  if (fewest < 0 || n < fewest) fewest = n;
  if (found++ || silent) return;
  printf("  first system, %d core points:", core);
  for (int p = 0; p < w; p++) {
    printf(" %d %s", p, s.upper[p] ? "upper" : "lower");
    for (int q = 0; q < w; q++)
      if (s.below[p] >> q & 1) printf(" >%d", q);
  }
  printf(", types");
  for (auto &[T, number] : s.types) {
    printf(" ");
    for (int p = 0; p < w; p++)
      if (T >> p & 1) printf("%d", p);
    printf("x%d", number);
  }
  printf("\n");
}

// One way to relate a new point x to the old points of W.
struct Step {
  const System *old;
  const vector<Antichain> *list; // the antichains of the old system
  System next;                   // the new system, still without its types
  vector<int> least, most; // for each old type, how many of its core points can be comparable to x
  bool fresh;              // can a core point be comparable to x and to no other point?
  vector<int> with;        // the antichains to which x can be added
  Sum missing;             // tau minus the sum over the old antichains
  int lowest, highest;     // the range for d_x
};

static void place(const System &old);

// Choose for the types i, i + 1, ... how many core points are comparable to x.
static void choose(const Step &step, size_t i, vector<int> &count, int sum) {
  const System &old = *step.old;
  if (sum > step.highest) return;
  if (i < old.types.size()) {
    for (int c = step.least[i]; c <= step.most[i]; c++) {
      count[i] = c;
      choose(step, i + 1, count, sum + c);
    }
    return;
  }
  choices++;
  // d(S + x) is d_x plus the number of points of N(S) outside N(x).
  Sum rest = 0;
  for (int a : step.with) {
    int outside = (*step.list)[a].d;
    for (size_t j = 0; j < old.types.size(); j++)
      if (old.types[j].first & (*step.list)[a].set) outside -= count[j];
    rest += power(outside);
  }
  for (int fresh = max(0, step.lowest - sum); fresh <= (step.fresh ? step.highest - sum : 0); fresh++) {
    int d = sum + fresh;
    if (d == 0) continue;
    // The new antichains contribute rest * 2^(-d).
    bool last = step.next.points == w;
    if (last) {
      if (step.missing >> (128 - d) || step.missing << d != rest) continue;
    } else {
      if ((rest >> d) << d != rest) {
        fprintf(stderr, "a number d(S) is greater than %d\n", UNIT);
        exit(3);
      }
      if (rest >> d >= step.missing) continue;
    }
    System next = step.next;
    int x = old.points;
    next.d[x] = d;
    for (size_t j = 0; j < old.types.size(); j++) {
      auto [T, number] = old.types[j];
      if (number > count[j]) next.types.push_back({T, number - count[j]});
      if (count[j]) next.types.push_back({T | 1 << x, count[j]});
    }
    if (fresh) next.types.push_back({1 << x, fresh});
    if (last) report(next);
    else place(next);
  }
}

// Add one point to a system in all possible ways.
static void place(const System &old) {
  int s = old.points;
  if (s >= 2 && !seen[s].insert(description(old)).second) return;
  vector<Antichain> list = antichains(old);
  Sum sigma = 0;
  for (auto &a : list) sigma += power(a.d);
  if (sigma >= tau) return;
  Step step;
  step.old = &old;
  step.list = &list;
  step.missing = tau - sigma;
  // The first bound of Lemma B.8. Its right side decreases in d.
  auto possible = [&](int d) {
    Sum sum = 0;
    for (auto &a : list) sum += power(max(a.d, d));
    return sum * ((1 << (w - s)) - 1) >= step.missing;
  };
  step.lowest = s ? old.d[s - 1] : 1;
  if (!possible(step.lowest)) return;
  step.highest = step.lowest;
  while (possible(step.highest + 1)) step.highest++;
  if (s + 1 == w) partial++;

  int uppers = 0;
  for (int p = 0; p < s; p++) uppers |= old.upper[p] << p;
  for (int upper = 1; upper >= 0; upper--) {
    if (s == 0 && !upper) continue; // duality
    for (int below = 0; below < 1 << s; below++)
      for (int above = 0; above < 1 << s; above++) {
        if (below & above) continue;
        // Points above an upper point are upper, points below a lower point are lower.
        if (upper ? above & ~uppers : below & uppers) continue;
        bool order = true;
        for (int p = 0; p < s; p++) {
          if (below >> p & 1 && (old.below[p] & ~below || above & ~old.above[p])) order = false;
          if (above >> p & 1 && old.above[p] & ~above) order = false;
        }
        if (!order) continue;
        step.next = old;
        step.next.types.clear();
        step.next.points = s + 1;
        step.next.upper[s] = upper;
        step.next.below[s] = below;
        step.next.above[s] = above;
        for (int p = 0; p < s; p++) {
          if (below >> p & 1) step.next.above[p] |= 1 << s;
          if (above >> p & 1) step.next.below[p] |= 1 << s;
        }
        // The rules for types, for each old type without x and with x.
        step.fresh = upper ? above == 0 : below == 0;
        step.least.clear();
        step.most.clear();
        bool types = true;
        for (auto &[T, number] : old.types) {
          bool without = upper ? !(T & uppers & below) : !(T & ~uppers & above);
          bool with = upper ? !(above & ~T) && !(T & ~uppers & ~below) : !(below & ~T) && !(T & uppers & ~above);
          if (!without && !with) types = false;
          step.least.push_back(without ? 0 : number);
          step.most.push_back(with ? number : 0);
        }
        if (!types) continue;
        step.with.clear();
        for (size_t a = 0; a < list.size(); a++)
          if (!(list[a].set & (below | above))) step.with.push_back((int)a);
        vector<int> count(old.types.size());
        choose(step, 0, count, 0);
      }
  }
}

// The least number of points of a system for K0 and N0, or -1.
static int solve(long long K0, int N0) {
  if (N0 > UNIT) {
    fprintf(stderr, "N0 can be at most %d\n", UNIT);
    exit(3);
  }
  auto start = chrono::steady_clock::now();
  int best = -1;
  // (4/3)^w 2^delta <= 2^N0 / K0, in integers
  auto allowed = [&]() {
    __int128 left = (__int128)K0 << delta, right = (__int128)1 << N0;
    for (int i = 0; i < w; i++) left *= 4, right *= 3;
    return left <= right;
  };
  for (delta = 0;; delta++) {
    for (w = 0; allowed(); w++) {
      if (w > MOST) {
        fprintf(stderr, "more than %d points outside the core are possible\n", MOST);
        exit(3);
      }
      if ((__int128)K0 << (w + delta) < (__int128)1 << N0) continue; // tau < 1, but the empty set gives 1
      tau = (Sum)K0 << (w + delta) << (UNIT - N0);
      found = partial = choices = 0;
      fewest = -1;
      if (w == 0) {
        if (tau == power(0)) found = 1, fewest = delta;
      } else {
        seen.assign(MOST + 1, {});
        place(System());
      }
      if (!silent)
        printf("w = %d, delta = %d, tau = %.6f: %lld systems, %lld partial systems on w - 1 points, %lld choices [%.1f s]\n", w,
               delta, (double)tau / (double)power(0), found, partial, choices,
               chrono::duration<double>(chrono::steady_clock::now() - start).count());
      fflush(stdout);
      if (fewest >= 0 && (best < 0 || fewest < best)) best = fewest;
    }
    if (w == 0) return best;
  }
}

int main(int argc, char **argv) {
  if (argc == 5 && !strcmp(argv[1], "-scan")) {
    silent = true;
    for (long long K0 = atoll(argv[3]) | 1; K0 <= atoll(argv[4]); K0 += 2) printf("%lld %d\n", K0, solve(K0, atoi(argv[2])));
    return 0;
  }
  if (argc != 3) {
    fprintf(stderr, "usage: order_search K0 N0, or order_search -scan N0 LOW HIGH\n");
    return 2;
  }
  long long K0 = atoll(argv[1]);
  int N0 = atoi(argv[2]), best = solve(K0, N0);
  if (best < 0) printf("no system: 2^i %lld is not in T(%d + i) for any i >= 0\n", K0, N0);
  else printf("2^i %lld is in T(%d + i) exactly for %d + i >= %d\n", K0, N0, N0, max(best, N0));
}
