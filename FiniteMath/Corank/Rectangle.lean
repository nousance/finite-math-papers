module

public import FiniteMath.Corank.Uniform
public import FiniteMath.Corank.SignProjection
public import FiniteMath.Corank.SignExact

@[expose] public section

/-!
# Uniform asymptotics for the rank of rectangular random sign matrices

The threshold on n works simultaneously for 1 ≤ k < m ≤ n, including
bounded m. Exact rank m−k and rank at most m−k have the same logarithmic
rate. The asymptotic argument uses only row extension and the exact-rank
lower bound. The column projection inequality is available separately.
-/

noncomputable section
namespace SignRectangle
open Filter
open scoped Topology

variable (K : Type*) [Field K] [CharZero K]

theorem sandwich {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    (2:ℝ)^(-(n:ℝ)*k) ≤ exactProbability K m n k ∧
    exactProbability K m n k ≤ probability K m n k ∧
    probability K m n k ≤ Corank.signProbability K n k :=
  ⟨exact_lower K hk hkm hmn, exact_le K m n k, square_upper K hkm.le hmn⟩

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n k : ℕ, N ≤ n → 1 ≤ k → k < m → m ≤ n →
      (2:ℝ)^(-(n:ℝ)*k) ≤ exactProbability K m n k ∧
      exactProbability K m n k ≤ probability K m n k ∧
      probability K m n k ≤ (2:ℝ)^(-(1-ε)*n*k) := by
  obtain ⟨N, h⟩ := Corank.signs K hε
  refine ⟨N, fun m n k hn hk hkm hmn => ?_⟩
  obtain ⟨hl, he, hu⟩ := sandwich K hk hkm hmn
  exact ⟨hl, he, hu.trans (h n k hn hk (hkm.trans_le hmn)).2⟩

/-- Literal counts over the reals with ordinary matrix rank. -/
theorem uniform_real_signs (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n k : ℕ, N ≤ n → 1 ≤ k → k < m → m ≤ n →
      let q :=
        (Nat.card {A : Matrix (Fin m) (Fin n) ℝ //
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank = m - k} : ℝ) / (2:ℝ)^(m*n)
      let p :=
        (Nat.card {A : Matrix (Fin m) (Fin n) ℝ //
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank ≤ m - k} : ℝ) / (2:ℝ)^(m*n)
      (2:ℝ)^(-(n:ℝ)*k) ≤ q ∧ q ≤ p ∧ p ≤ (2:ℝ)^(-(1-ε)*n*k) ∧
      |(-Real.log q)/(Real.log 2*((n:ℝ)*k))-1| ≤ ε ∧
      |(-Real.log p)/(Real.log 2*((n:ℝ)*k))-1| ≤ ε := by
  obtain ⟨N, h⟩ := uniform ℝ hε
  refine ⟨N, fun m n k hn hk hkm hmn => ?_⟩
  obtain ⟨hl, he, hu⟩ := h m n k hn hk hkm hmn
  have hx : 0 < (n:ℝ)*k := mul_pos (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast hk)
  refine ⟨hl, he, hu, ?_, ?_⟩
  · rw [neg_mul] at hl
    rw [mul_assoc] at hu
    exact Corank.log_ratio hx hl (he.trans hu)
  · rw [neg_mul] at hl
    rw [mul_assoc] at hu
    exact Corank.log_ratio hx (hl.trans he) hu

/-- Every admissible choice of the short side and corank, including a
constant short side, gives both limits. -/
theorem limit_real_signs (m k : ℕ → ℕ)
    (ha : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n < m n ∧ m n ≤ n) :
    Tendsto (fun n : ℕ =>
      (-Real.log (exactProbability ℝ (m n) n (k n)))/(Real.log 2*((n:ℝ)*k n)))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ =>
      (-Real.log (probability ℝ (m n) n (k n)))/(Real.log 2*((n:ℝ)*k n)))
      atTop (𝓝 1) := by
  constructor <;> apply Metric.tendsto_nhds.mpr <;> intro ε hε
  · obtain ⟨N, h⟩ := uniform_real_signs (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N, ha] with n hn h'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h (m n) n (k n) hn h'.1 h'.2.1 h'.2.2).2.2.2.1 (by linarith)
  · obtain ⟨N, h⟩ := uniform_real_signs (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N, ha] with n hn h'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h (m n) n (k n) hn h'.1 h'.2.1 h'.2.2).2.2.2.2 (by linarith)

end SignRectangle
