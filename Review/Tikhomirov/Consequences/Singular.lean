module

public import Review.Tikhomirov.Consequences.Kernel
public import Review.Tikhomirov.Consequences.Columns

@[expose] public section

/-!
# The singularity probability, from Theorem A

The two consequences of Theorem A stated in TeX 119-124, with Theorem A as a
hypothesis.

* `singularityBernoulli_of_theoremA :
  Statements.theoremA → Statements.singularityBernoulli`:
  `(1-p)^n ≤ P{B_n(p) is singular} ≤ (1-p+ε)^n` for `n ≥ n₀(p, ε)`.
* `singularitySigns_of_theoremA :
  Statements.theoremA → Statements.singularitySigns`:
  `(1/2-ε)^n ≤ P{M_n is singular} ≤ (1/2+ε)^n` for `n ≥ n₀(ε)`, `M_n` the `±1`
  matrix. In fact `(1/2)^n ≤ P{M_n is singular}` for `n ≥ 2`
  (`half_pow_le_prob_det_signMat_eq_zero`).

Both are also proved at fixed parameters: `TheoremAAt p ε` is the body of
`Statements.theoremA` at `(p, ε)`, and

* `singularityBernoulliAt_of_theoremAAt` uses Theorem A at the same `(p, ε)`,
  at `s = 0` only, and needs only `0 ≤ p ≤ 1`;
* `singularitySignsAt_of_theoremAAt` uses Theorem A at `(1/2, ε)`, at
  `s = -1/2` only.

The thresholds: `n₀` of Theorem A for the Bernoulli statement (Theorem A has
`n₀ ≥ 1`, which the lower bound needs: for `n = 0` the determinant is `1`),
`max(n₀, 2)` for the `±1` statement.
-/

namespace Tikhomirov.Consequences

open Finset

noncomputable section

/-! ## The statements at fixed parameters -/

/-- The body of `Statements.theoremA` at fixed `p, ε`. No range of the
parameters is assumed. -/
def TheoremAAt (p ε : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∃ C : ℝ, 0 < n₀ ∧ 0 < C ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ s : ℝ, -1 ≤ s → s ≤ 0 → ∀ t : ℝ, 0 < t →
      prob (bernMat p (Fin n) (Fin n))
          (fun M => smin (shiftMat s M) ≤ t / Real.sqrt n)
        ≤ (1 - p + ε) ^ n + C * t

/-- The body of `Statements.singularityBernoulli` at fixed `p, ε`. -/
def SingularityBernoulliAt (p ε : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (1 - p) ^ n ≤ prob (bernMat p (Fin n) (Fin n)) (fun M => (shiftMat 0 M).det = 0) ∧
    prob (bernMat p (Fin n) (Fin n)) (fun M => (shiftMat 0 M).det = 0) ≤ (1 - p + ε) ^ n

/-- The body of `Statements.singularitySigns` at fixed `ε`. -/
def SingularitySignsAt (ε : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (1 / 2 - ε) ^ n ≤ prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (signMat M).det = 0) ∧
    prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (signMat M).det = 0) ≤ (1 / 2 + ε) ^ n

/-- `Statements.theoremA` is `TheoremAAt` on the range of Theorem A. -/
theorem theoremA_iff :
    Statements.theoremA ↔ ∀ p ε : ℝ, 0 < p → p ≤ 1 / 2 → 0 < ε → TheoremAAt p ε :=
  Iff.rfl

theorem singularityBernoulli_iff :
    Statements.singularityBernoulli ↔
      ∀ p ε : ℝ, 0 < p → p ≤ 1 / 2 → 0 < ε → SingularityBernoulliAt p ε :=
  Iff.rfl

theorem singularitySigns_iff :
    Statements.singularitySigns ↔ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SingularitySignsAt ε :=
  Iff.rfl

/-! ## Lower bounds -/

/-- `(1-p)^n ≤ P{B_n(p) is singular}` for `n ≥ 1` (TeX 119): the first column
is zero with probability `(1-p)^n`. -/
theorem one_sub_pow_le_prob_det_eq_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (hn : 0 < n) :
    (1 - p) ^ n ≤ prob (bernMat p (Fin n) (Fin n)) (fun M => (shiftMat 0 M).det = 0) := by
  have hcol : prob (bernMat p (Fin n) (Fin n)) (fun M => ∀ i, M i ⟨0, hn⟩ = false)
      = (1 - p) ^ n := by
    have h := prob_bernMat_col_false (ι := Fin n) (κ := Fin n) p ⟨0, hn⟩
    rwa [Fintype.card_fin] at h
  have hmono : prob (bernMat p (Fin n) (Fin n)) (fun M => ∀ i, M i ⟨0, hn⟩ = false)
      ≤ prob (bernMat p (Fin n) (Fin n)) (fun M => (shiftMat 0 M).det = 0) :=
    prob_mono (isLaw_bernMat hp0 hp1 _ _).nonneg fun M hM =>
      det_shiftMat_zero_of_col_false M ⟨0, hn⟩ hM
  exact hcol.symm.le.trans hmono

/-- `(1/2)^n ≤ P{M_n is singular}` for `n ≥ 2`, `M_n` the `±1` matrix: the
first two columns are equal with probability `(1/2)^n`. -/
theorem half_pow_le_prob_det_signMat_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) ^ n
      ≤ prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (signMat M).det = 0) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have h01 : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hcols : prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => ∀ i, M i ⟨0, h0⟩ = M i ⟨1, h1⟩)
      = (1 / 2) ^ n := by
    have h := prob_bernMat_half_cols_eq (ι := Fin n) (κ := Fin n) h01
    rwa [Fintype.card_fin] at h
  have hmono : prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => ∀ i, M i ⟨0, h0⟩ = M i ⟨1, h1⟩)
      ≤ prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (signMat M).det = 0) :=
    prob_mono (isLaw_bernMat (p := 1 / 2) (by norm_num) (by norm_num) _ _).nonneg fun M hM =>
      det_signMat_eq_zero_of_cols_eq M h01 hM
  exact hcols.symm.le.trans hmono

/-! ## The consequences at fixed parameters -/

/-- TeX 119-122 at fixed `(p, ε)`: Theorem A at `(p, ε)` (used at `s = 0`
only) gives `(1-p)^n ≤ P{B_n(p) is singular} ≤ (1-p+ε)^n` for `n ≥ n₀`, with
the same `n₀`. -/
theorem singularityBernoulliAt_of_theoremAAt {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : TheoremAAt p ε) : SingularityBernoulliAt p ε := by
  obtain ⟨n₀, C, hn₀, hC, hA⟩ := h
  refine ⟨n₀, fun n hn => ⟨?_, ?_⟩⟩
  · exact one_sub_pow_le_prob_det_eq_zero hp0 hp1 (lt_of_lt_of_le hn₀ hn)
  · exact prob_det_eq_zero_le hp0 hp1 0 hC fun t ht => hA n hn 0 (by norm_num) le_rfl t ht

/-- TeX 123-124 at fixed `ε ∈ [0, 1/2]`: Theorem A at `(1/2, ε)` (used at
`s = -1/2` only) gives `(1/2-ε)^n ≤ P{M_n is singular} ≤ (1/2+ε)^n` for
`n ≥ max(n₀, 2)`. -/
theorem singularitySignsAt_of_theoremAAt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (h : TheoremAAt (1 / 2) ε) : SingularitySignsAt ε := by
  obtain ⟨n₀, C, _, hC, hA⟩ := h
  refine ⟨max n₀ 2, fun n hn => ⟨?_, ?_⟩⟩
  · have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hpow : (1 / 2 - ε) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    exact hpow.trans (half_pow_le_prob_det_signMat_eq_zero hn2)
  · have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have h1 : prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (signMat M).det = 0)
        = prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (shiftMat (-1 / 2) M).det = 0) :=
      prob_congr _ fun M => det_signMat_eq_zero_iff M
    have h2 : prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (shiftMat (-1 / 2) M).det = 0)
        ≤ (1 - 1 / 2 + ε) ^ n :=
      prob_det_eq_zero_le (p := 1 / 2) (by norm_num) (by norm_num) (-1 / 2) hC
        fun t ht => hA n hn0 (-1 / 2) (by norm_num) (by norm_num) t ht
    have e : (1 : ℝ) - 1 / 2 + ε = 1 / 2 + ε := by ring
    rw [e] at h2
    rw [h1]
    exact h2

/-! ## The consequences as stated in `Statements.lean` -/

/-- **TeX 119-122.** Theorem A implies
`P{B_n(p) is singular} = (1 - p + o(1))^n` for fixed `p ∈ (0, 1/2]`. -/
theorem singularityBernoulli_of_theoremA (h : Statements.theoremA) :
    Statements.singularityBernoulli :=
  singularityBernoulli_iff.mpr fun p ε hp0 hp1 hε =>
    singularityBernoulliAt_of_theoremAAt hp0.le (by linarith)
      (theoremA_iff.mp h p ε hp0 hp1 hε)

/-- **TeX 123-124.** Theorem A implies the conjecture (1.1) of the paper:
`P{M_n is singular} = (1/2 + o(1))^n` for the `n × n` matrix `M_n` with
independent uniform `±1` entries. -/
theorem singularitySigns_of_theoremA (h : Statements.theoremA) : Statements.singularitySigns :=
  singularitySigns_iff.mpr fun ε hε0 hε1 =>
    singularitySignsAt_of_theoremAAt hε0.le hε1.le
      (theoremA_iff.mp h (1 / 2) ε (by norm_num) le_rfl hε0)

end

end Tikhomirov.Consequences
