module

public import FiniteMath.Corank.Average
public import FiniteMath.Corank.Corank
public import FiniteMath.Corank.Heavy
public import FiniteMath.Corank.Light
public import FiniteMath.Corank.Parameters
public import FiniteMath.Corank.Selection

@[expose] public section

/-!
# Uniform asymptotics for the rank of random sign matrices

For every ε > 0 the logarithmic error is at most ε n k simultaneously
for 1 ≤ k < n and all sufficiently large n. The field is of
characteristic zero. The final two statements are over the reals and
spell out the matrix count and normalization directly.
-/

noncomputable section
namespace Corank
open Filter
open scoped Topology
variable (K : Type*) [Field K] [CharZero K]

theorem small : Small K := by
  intro ε hε
  apply Sparse.uniform_tail K _ hε
  intro δ τ hd hd' ht ht' _
  obtain ⟨N, α, hα, h⟩ := Regime.eventually_exists hd hd' ht ht'
  refine ⟨N, α, hα, fun n k hn hk hkn => ?_⟩
  obtain ⟨p, hp⟩ := h n k hn hk hkn
  exact (Regime.avoiding_le K p (fun E =>
    p.fixed_of_cases E (p.heavy_le E) (p.light_le E))).trans hp

theorem binary {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k ≤ n →
      (2:ℝ)^(-(n:ℝ)*k) ≤ Sparse.tail K n k ∧
      Sparse.tail K n k ≤ (2:ℝ)^(-(1-ε)*n*k) :=
  binary_of_small K (small K) hε

theorem signs {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k < n →
      (2:ℝ)^(-(n:ℝ)*k) ≤ signProbability K n k ∧
      signProbability K n k ≤ (2:ℝ)^(-(1-ε)*n*k) :=
  signs_of_small K (small K) hε

/-- Rank is the usual rank of a real matrix. The ratio on the left
is the probability of rank at most n-k for independent fair signs.
The range omits k=n because the zero matrix has no sign entries. -/
theorem uniform_real_signs (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k < n →
      let p :=
        (Nat.card {A : Matrix (Fin n) (Fin n) ℝ //
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank ≤ n - k} : ℝ) /
        (2:ℝ)^(n*n)
      (2:ℝ)^(-(n:ℝ)*k) ≤ p ∧ p ≤ (2:ℝ)^(-(1-ε)*n*k) ∧
      |(-Real.log p)/(Real.log 2*((n:ℝ)*k))-1| ≤ ε := by
  obtain ⟨N, h⟩ := signs ℝ hε
  refine ⟨N, fun n k hn hk hkn => ?_⟩
  obtain ⟨hl, hu⟩ := h n k hn hk hkn
  refine ⟨hl, hu, log_ratio (mul_pos (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast hk)) ?_ ?_⟩
  · rwa [← neg_mul]
  · rwa [← mul_assoc]

/-- Every admissible corank sequence has the same normalized limit. -/
theorem limit_real_signs (k : ℕ → ℕ) (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n < n) :
    Tendsto (fun n : ℕ =>
      let p :=
        (Nat.card {A : Matrix (Fin n) (Fin n) ℝ //
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank ≤ n - k n} : ℝ) /
        (2:ℝ)^(n*n)
      (-Real.log p)/(Real.log 2*((n:ℝ)*k n))) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, h⟩ := uniform_real_signs (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N, hk] with n hn ha
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (h n (k n) hn ha.1 ha.2).2.2 (by linarith)

end Corank
