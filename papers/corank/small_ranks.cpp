// Exact rank distribution of N x N sign matrices for N <= 7.
//
//   c++ -std=c++20 -O3 -pthread small_ranks.cpp -o small_ranks && ./small_ranks
//
// By the border identity of Paper 1 (section 1.2) a sign matrix of order d+1 has rank r+1
// for 2^(2d+1) times as many matrices as there are zero-one matrices of order d and rank r.
// The program lists the multisets of d rows from {0,1}^d, weighted by their numbers of
// orders, and finds real ranks by elimination modulo 2^31-1. No minor of order <= 6 reaches
// this prime. The weights must sum to 2^(d^2).
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>
using u64 = std::uint64_t;
constexpr u64 P = 2147483647;
constexpr int D = 6;
static u64 power(u64 a, u64 e) { u64 r = 1; for (; e; e >>= 1, a = a * a % P) if (e & 1) r = r * a % P; return r; }

struct Search {
  int d;
  std::array<std::array<u64, D>, D> basis{};  // each row has a one at its pivot
  std::array<int, D> pivot{};
  std::array<u64, D + 1> count{};
  // `left` rows still to choose, none below `least`; `run` copies of the last row so far.
  void go(int left, int least, int run, int rank, u64 orders) {
    if (!left) { count[rank] += orders; return; }
    for (int v = least; v < (1 << d); ++v) {
      const int copies = v == least ? run + 1 : 1;
      std::array<u64, D> x{};
      for (int j = 0; j < d; ++j) x[j] = v >> j & 1;
      for (int i = 0; i < rank; ++i)
        if (u64 f = x[pivot[i]]) for (int j = 0; j < d; ++j) x[j] = (x[j] + (P - f) * basis[i][j]) % P;
      int c = 0;
      while (c < d && !x[c]) ++c;
      if (c < d) {
        const u64 inverse = power(x[c], P - 2);
        for (int j = 0; j < d; ++j) basis[rank][j] = x[j] * inverse % P;
        pivot[rank] = c;
      }
      // After choosing the m-th row the number of orders is multiplied by m / copies.
      go(left - 1, v, copies, rank + (c < d), orders * u64(d - left + 1) / copies);
    }
  }
};

int main() {
  for (int d = 3; d <= D; ++d) {
    std::array<u64, D + 1> total{};
    std::vector<Search> parts(1 << d);
    std::atomic<int> next{0};
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < std::max(1u, std::thread::hardware_concurrency()); ++t)
      pool.emplace_back([&] {
        for (int v; (v = next++) < (1 << d);) {
          Search& s = parts[v];
          s.d = d;
          int rank = 0;
          if (v) {
            int c = 0;
            while (!(v >> c & 1)) ++c;
            for (int j = 0; j < d; ++j) s.basis[0][j] = v >> j & 1;
            s.pivot[0] = c;
            rank = 1;
          }
          s.go(d - 1, v, 1, rank, 1);
        }
      });
    for (auto& t : pool) t.join();
    u64 sum = 0;
    for (auto& s : parts) for (int r = 0; r <= d; ++r) total[r] += s.count[r];
    for (u64 c : total) sum += c;
    if (sum != u64(1) << (d * d)) { std::puts("the counts do not sum to 2^(d^2)"); return 1; }
    const int n = d + 1;
    std::printf("zero-one matrices of order %d by rank:", d);
    for (int r = 0; r <= d; ++r) std::printf(" %llu", (unsigned long long)total[r]);
    std::printf("\n");
    u64 tail = 0;
    std::vector<u64> tails(n);
    for (int r = 0; r <= d; ++r) { tail += total[r]; if (r < d) tails[d - r] = tail; }
    for (int k = 1; k < n; ++k)
      std::printf("  signs n=%d k=%d: Pr(rank <= n-k) = %.4g, 2^(-nk) = %.4g\n", n, k, double(tails[k]) / double(sum), std::pow(2.0, -n * k));
  }
}
