// How often does a singular random matrix show a simple cause?
//
//   c++ -std=c++20 -O3 -march=native -pthread causes.cpp -o causes
//   ./causes signs N SAMPLES [SEED [THREADS]]        entries -1, 1 with probability 1/2 each
//   ./causes bits P N SAMPLES [SEED [THREADS]]       entries 1 with probability P, otherwise 0
//
// A simple cause is a zero row or column, or two rows or two columns that are equal
// (for signs also opposite). Singularity is decided exactly: the determinant is computed
// modulo the prime 2^61-1, which exceeds Hadamard's bound for N <= 25.
// One line is printed: law, N, samples, singular, with a cause, share with its standard
// error, estimated probability of singularity, and the leading formula of the papers.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <thread>
#include <vector>
using u64 = std::uint64_t;
using u128 = unsigned __int128;
constexpr u64 P = (u64(1) << 61) - 1;
static u64 mul(u64 a, u64 b) {
  u128 t = u128(a) * b;
  u64 r = u64(t & P) + u64(t >> 61);
  return r >= P ? r - P : r;
}
static u64 sub(u64 a, u64 b) { return a >= b ? a - b : a + P - b; }

struct Count { u64 singular = 0, cause = 0; };

static bool singular(const std::vector<std::uint32_t>& rows, int n, bool signs) {
  u64 a[25][25];
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) a[i][j] = (rows[i] >> j & 1) ? 1 : (signs ? P - 1 : 0);
  for (int c = 0; c < n; ++c) {
    int p = c;
    while (p < n && !a[p][c]) ++p;
    if (p == n) return true;
    if (p != c) for (int j = c; j < n; ++j) std::swap(a[p][j], a[c][j]);
    for (int i = c + 1; i < n; ++i) {
      u64 f = a[i][c];
      if (!f) continue;
      for (int j = c + 1; j < n; ++j) a[i][j] = sub(mul(a[c][c], a[i][j]), mul(f, a[c][j]));
    }
  }
  return false;
}

static bool cause(const std::vector<std::uint32_t>& lines, int n, bool signs) {
  const std::uint32_t full = (std::uint32_t(1) << n) - 1;
  for (int i = 0; i < n; ++i) {
    if (!signs && !lines[i]) return true;
    for (int j = 0; j < i; ++j)
      if (lines[i] == lines[j] || (signs && lines[i] == (lines[j] ^ full))) return true;
  }
  return false;
}

int main(int argc, char** argv) {
  std::vector<std::string> v(argv + 1, argv + argc);
  if (v.size() < 3 || (v[0] != "signs" && v[0] != "bits") || (v[0] == "bits" && v.size() < 4)) {
    std::fprintf(stderr, "usage: causes signs N SAMPLES [SEED [THREADS]] | causes bits P N SAMPLES [SEED [THREADS]]\n");
    return 2;
  }
  const bool signs = v[0] == "signs";
  const double p1 = signs ? 0.5 : std::stod(v[1]);
  const std::size_t o = signs ? 1 : 2;
  const int n = std::stoi(v[o]);
  const u64 samples = std::stoull(v[o + 1]);
  const u64 seed = v.size() > o + 2 ? std::stoull(v[o + 2]) : 1;
  const unsigned threads = v.size() > o + 3 ? std::stoul(v[o + 3]) : 8;
  if (n < 2 || n > 25 || !(p1 > 0 && p1 < 1) || !threads) { std::fprintf(stderr, "need 2 <= N <= 25, 0 < P < 1 and a thread\n"); return 2; }
  // An entry is 1 if a 32-bit draw is below this. The rounding of P is below 2^-32.
  const u64 below = u64(std::llround(p1 * 4294967296.0));
  std::vector<Count> counts(threads);
  std::vector<std::thread> pool;
  for (unsigned t = 0; t < threads; ++t)
    pool.emplace_back([&, t] {
      std::seed_seq s{u64(seed), u64(t), u64(n)};
      std::mt19937_64 rng(s);
      std::vector<std::uint32_t> rows(n), cols(n);
      Count c;
      for (u64 k = samples / threads + (t < samples % threads); k--;) {
        for (int i = 0; i < n; ++i) {
          std::uint32_t r = 0;
          if (p1 == 0.5) r = std::uint32_t(rng()) & ((std::uint32_t(1) << n) - 1);
          else for (int j = 0; j < n; j += 2) {
            u64 w = rng();
            r |= std::uint32_t((w & 0xffffffffu) < below) << j;
            if (j + 1 < n) r |= std::uint32_t((w >> 32) < below) << (j + 1);
          }
          rows[i] = r;
        }
        for (int j = 0; j < n; ++j) {
          cols[j] = 0;
          for (int i = 0; i < n; ++i) cols[j] |= (rows[i] >> j & 1) << i;
        }
        if (cause(rows, n, signs) || cause(cols, n, signs)) ++c.singular, ++c.cause;
        else if (singular(rows, n, signs)) ++c.singular;
      }
      counts[t] = c;
    });
  for (auto& t : pool) t.join();
  Count s;
  for (auto& c : counts) s.singular += c.singular, s.cause += c.cause;
  const double share = s.singular ? double(s.cause) / s.singular : 0;
  const double pairs = n * (n - 1) / 2.0;
  const double formula = signs ? 4 * pairs * std::pow(0.5, n)
                               : 2 * n * std::pow(1 - p1, n) + 2 * pairs * std::pow(p1 * p1 + (1 - p1) * (1 - p1), n);
  std::printf("%s n=%d samples=%llu singular=%llu cause=%llu share=%.4f+-%.4f P(singular)=%.4g+-%.1g formula=%.4g formula/P=%.3f\n",
              signs ? "signs" : ("bits P(1)=" + v[1]).c_str(), n, (unsigned long long)samples, (unsigned long long)s.singular,
              (unsigned long long)s.cause, share, std::sqrt(share * (1 - share) / std::max<double>(s.singular, 1)),
              double(s.singular) / samples, std::sqrt(double(s.singular)) / samples, formula, formula * samples / s.singular);
}
