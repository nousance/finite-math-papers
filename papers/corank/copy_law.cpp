// Exact rank counts for sign matrices against the leading term C(m,n)+C(n,m) of Theorem 1.2.
// With n columns, the rows span an increasing chain of flats, meaning sets of all sign vectors
// in a real subspace, taken up to sign. We merge flats with equal invariants under signed
// permutations of the columns and count row sequences. Usage: copy_law [largest order, 4 to 9].
#include <algorithm>
#include <array>
#include <bitset>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
using u64 = std::uint64_t;
using i128 = __int128;
using ld = long double;
using Types = std::bitset<256>;
constexpr u64 P = 2147483647;  // above every minor of order at most 9 (Hadamard: 3^9)

u64 inverse(u64 a) {
  u64 r = 1;
  for (u64 e = P - 2; e; e >>= 1, a = a * a % P) if (e & 1) r = r * a % P;
  return r;
}
u64 mix(u64 h) {
  h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ULL;
  return h ^ (h >> 33);
}
int sign(int type, int column) { return column && (type >> (column - 1) & 1) ? -1 : 1; }

struct Flat { std::vector<int> rows; Types types; };

// All types in the span of the given rows, by reduced elimination modulo P.
Flat close(std::vector<int> rows, int n) {
  std::vector<std::array<u64, 9>> basis;
  std::vector<int> pivot;
  auto residue = [&](int type, int j) { return sign(type, j) > 0 ? u64(1) : P - 1; };
  for (int type : rows) {
    std::array<u64, 9> x{};
    for (int j = 0; j < n; ++j) x[j] = residue(type, j);
    for (size_t i = 0; i < basis.size(); ++i)
      if (u64 f = x[pivot[i]]) for (int j = 0; j < n; ++j) x[j] = (x[j] + (P - f) * basis[i][j]) % P;
    int c = 0;
    while (c < n && !x[c]) ++c;
    if (c == n) continue;
    u64 f = inverse(x[c]);
    for (int j = 0; j < n; ++j) x[j] = x[j] * f % P;
    for (auto& b : basis) if (u64 g = b[c]) for (int j = 0; j < n; ++j) b[j] = (b[j] + (P - g) * x[j]) % P;
    basis.push_back(x);
    pivot.push_back(c);
  }
  Flat flat{std::move(rows), {}};
  for (int type = 0; type < 1 << (n - 1); ++type) {
    bool in = true;
    for (int j = 0; j < n && in; ++j) {
      u64 value = 0;
      for (size_t i = 0; i < basis.size(); ++i) value = (value + residue(type, pivot[i]) * basis[i][j]) % P;
      in = value == residue(type, j);
    }
    flat.types[type] = in;
  }
  return flat;
}

// Hash of the second and fourth moments of the types, invariant under signed permutations of columns.
u64 invariant(const Types& types, int n) {
  std::vector<int> list;
  for (int t = 0; t < 1 << (n - 1); ++t) if (types[t]) list.push_back(t);
  int two[9][9]{};
  static int four[9][9][9][9];
  for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) for (int t : list) two[i][j] += sign(t, i) * sign(t, j);
  for (int i = 0; i < n; ++i) for (int j = i; j < n; ++j) for (int k = j; k < n; ++k) for (int l = k; l < n; ++l) {
    int sum = 0;
    for (int t : list) sum += sign(t, i) * sign(t, j) * sign(t, k) * sign(t, l);
    int a[4] = {i, j, k, l};
    do four[a[0]][a[1]][a[2]][a[3]] = sum; while (std::next_permutation(a, a + 4));
  }
  std::vector<std::vector<u64>> color(n, std::vector<u64>(n));
  for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) color[i][j] = mix(std::abs(two[i][j]) * 1000003ULL + (i == j) * 77 + list.size());
  for (int round = 0; round < 3; ++round) {
    auto next = color;
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
      u64 h = 0;
      for (int k = 0; k < n; ++k) {
        h += mix(color[i][k] * 3 + color[k][j] * 5 + u64(two[i][j] * two[j][k] * two[k][i] + 1000000000LL));
        for (int l = 0; l < n; ++l)
          h += mix(color[i][k] * 7 + color[j][l] * 11 + color[k][l] * 13 + color[i][l] * 17 + color[j][k] * 19
                   + u64(std::abs(four[i][j][k][l])) * 23 + u64((long long)four[i][j][k][l] * two[i][j] * two[k][l] + (1LL << 40)) * 29);
      }
      next[i][j] = mix(color[i][j] * 31 + h);
    }
    color = next;
  }
  u64 h = 0;
  for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) h += mix(color[i][j] + (i == j));
  return mix(h + list.size());
}

// counts[m][r]: the m by n sign matrices of rank r, divided by 2^(m+n-1), for m <= rows.
std::vector<std::vector<i128>> rank_counts(int n, int rows) {
  std::vector<std::vector<Flat>> level(n + 1);
  std::vector<std::vector<std::map<int, int>>> step(n + 1);
  level[1].push_back(close({0}, n));
  for (int r = 1; r < n; ++r) {
    std::unordered_map<u64, int> index;
    for (const Flat& flat : level[r]) {
      auto& next = step[r].emplace_back();
      Types seen = flat.types;
      for (int t = 0; t < 1 << (n - 1); ++t) if (!seen[t]) {
        auto generators = flat.rows;
        generators.push_back(t);
        Flat larger = close(generators, n);
        int added = int((larger.types & ~seen).count());
        seen |= larger.types;
        auto [it, fresh] = index.try_emplace(invariant(larger.types, n), int(level[r + 1].size()));
        if (fresh) level[r + 1].push_back(larger);
        else if (level[r + 1][it->second].types.count() != larger.types.count()) std::abort();
        next[it->second] += added;
      }
    }
  }
  step[n].resize(level[n].size());
  // The first row is positive after column signs, so it contributes one type.
  std::vector<std::vector<i128>> now(n + 1), counts(rows + 1, std::vector<i128>(n + 1));
  for (int r = 1; r <= n; ++r) now[r].resize(level[r].size());
  now[1][0] = 1;
  for (int m = 1; m <= rows; ++m) {
    if (m > 1) {
      auto next = now;
      for (auto& v : next) std::fill(v.begin(), v.end(), 0);
      for (int r = 1; r <= n; ++r) for (size_t a = 0; a < now[r].size(); ++a) {
        next[r][a] += now[r][a] * i128(level[r][a].types.count());
        for (auto [b, added] : step[r][a]) next[r + 1][b] += now[r][a] * added;
      }
      now = next;
    }
    for (int r = 1; r <= n; ++r) for (i128 x : now[r]) counts[m][r] += x;
  }
  return counts;
}

ld stirling(int n, int r) {
  std::vector<ld> s(r + 1);
  s[0] = 1;
  for (int i = 1; i <= n; ++i) { for (int j = r; j; --j) s[j] = j * s[j] + s[j - 1]; s[0] = 0; }
  return s[r];
}

int main(int argc, char** argv) {
  int top = argc > 1 ? std::atoi(argv[1]) : 9;
  if (top < 4 || top > 9) return 2;
  std::vector<std::vector<std::vector<i128>>> counts(top + 1);
  for (int n = 4; n <= top; ++n) {
    counts[n] = rank_counts(n, top);
    for (int m = 4; m < n; ++m) for (int r = 1; r <= m; ++r) if (counts[n][m][r] != counts[m][n][r]) {
      std::puts("the counts are not symmetric"); return 1;
    }
    i128 total = 0;
    for (i128 x : counts[n][n]) total += x;
    if (total != i128(1) << (n - 1) * (n - 1)) { std::puts("wrong total"); return 1; }
    std::printf("order %d, exact probability of rank r over the leading term:", n);
    for (int r = 1; r < n; ++r) {
      ld count = ld(counts[n][n][r]) * std::exp2l(2 * n - 1);
      ld lead = (r < 3 ? 1 : 2) * stirling(n, r) * std::exp2l(n * n - (n - 1) * (n - r));
      std::printf(" %.3Lf", count / lead);
    }
    std::puts("");
  }
  if (top < 8) return 0;
  // Rank four has at most eight types on each side. Invert the two sums over partitions for the number
  // of a by b tables without repeated types, then insert them again at any order.
  i128 table[9][9]{}, small[9][9]{};
  for (int i = 0; i <= 8; ++i) for (int j = 0; j <= i; ++j) small[i][j] = !i ? 1 : !j ? 0 : j * (j < i ? small[i - 1][j] : 0) + small[i - 1][j - 1];
  for (int a = 4; a <= 8; ++a) for (int b = 4; b <= 8; ++b) {
    table[a][b] = counts[b][a][4];  // divided by 2^(a+b-1)
    for (int x = 4; x <= a; ++x) for (int y = 4; y <= b; ++y) if (x < a || y < b) table[a][b] -= small[a][x] * small[b][y] * table[x][y];
  }
  for (int n : {20, 30, 40, 60, 100, 200}) {
    ld ratio = 0;
    for (int a = 4; a <= 8; ++a) for (int b = 4; b <= 8; ++b)
      ratio += ld(table[a][b]) * (stirling(n, a) * std::exp2l(-3 * n)) * (stirling(n, b) / stirling(n, 4)) * std::exp2l(2);
    std::printf("order %d, rank four: %.6Lf, and 1+4(15/16)^n is %.6Lf\n", n, ratio, 1 + 4 * std::pow(15.0L / 16, n));
  }
}
