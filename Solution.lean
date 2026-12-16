module

public import FiniteMath.Corank.Rectangle
public import FiniteMath.Corank.Uniform

public section

namespace FiniteMath.Review.Signs

/-- The cost of losing at least k dimensions is asymptotic to n k bits,
uniformly for every integer k between 1 and n−1. -/
theorem uniform_square (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k < n →
      let p :=
        (Nat.card {A : Matrix (Fin n) (Fin n) ℝ //
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank ≤ n - k} : ℝ) /
        (2 : ℝ)^(n*n)
      (2 : ℝ)^(-(n : ℝ)*k) ≤ p ∧ p ≤ (2 : ℝ)^(-(1-ε)*n*k) ∧
      |(-Real.log p)/(Real.log 2*((n : ℝ)*k))-1| ≤ ε := by
  exact Corank.uniform_real_signs ε hε

/-- For m rows and n ≥ m columns, q is the exact probability and p is the
tail probability. The exponent uses the longer side n, even when m is fixed. -/
theorem rectangular_exact_and_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n k : ℕ, N ≤ n → 1 ≤ k → k < m → m ≤ n →
      let q :=
        (Nat.card {A : Matrix (Fin m) (Fin n) ℝ //
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank = m - k} : ℝ) / (2 : ℝ)^(m*n)
      let p :=
        (Nat.card {A : Matrix (Fin m) (Fin n) ℝ //
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank ≤ m - k} : ℝ) / (2 : ℝ)^(m*n)
      (2 : ℝ)^(-(n : ℝ)*k) ≤ q ∧ q ≤ p ∧ p ≤ (2 : ℝ)^(-(1-ε)*n*k) ∧
      |(-Real.log q)/(Real.log 2*((n : ℝ)*k))-1| ≤ ε ∧
      |(-Real.log p)/(Real.log 2*((n : ℝ)*k))-1| ≤ ε := by
  exact SignRectangle.uniform_real_signs ε hε

end FiniteMath.Review.Signs
