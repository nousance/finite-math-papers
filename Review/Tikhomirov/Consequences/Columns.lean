module

public import Review.Tikhomirov.Prob
public import Review.Tikhomirov.Reduction.BernMat

@[expose] public section

/-!
# Exact probabilities of two events for a Bernoulli matrix

* `prob_bernMat_col_false`: a given column of a Bernoulli(`p`) matrix with rows
  indexed by `ι` is zero with probability exactly `(1 - p)^{|ι|}`. This is the
  sentence of TeX 119: "the probability that the first column of `B_n(p)` is
  equal to zero, is `(1-p)^n`". It holds for every real `p`.
* `prob_bernMat_half_cols_eq`: two given distinct columns of a Bernoulli(`1/2`)
  matrix with rows indexed by `ι` are equal with probability exactly
  `(1/2)^{|ι|}`. This is the lower bound for the `±1` matrix, which the paper
  does not spell out.

Both are proved for rows (`prob_bernMat_row_false`,
`prob_bernMat_half_rows_eq`), the rows being the independent coordinates in the
definition of `bernMat`, and transported to columns by the invariance of the
law under transposition (`Reduction.prob_bernMat_swap`).
-/

namespace Tikhomirov.Consequences

open Finset

noncomputable section

/-- The probability of a single outcome is its weight. -/
theorem prob_eq_point {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (a : Ω) :
    prob μ (fun ω => ω = a) = μ a := by
  show ∑ ω, μ ω * ind (ω = a) = μ a
  rw [sum_eq_single a]
  · rw [ind_of (rfl : a = a), mul_one]
  · intro b _ hb
    rw [ind_of_not hb, mul_zero]
  · intro h
    exact absurd (mem_univ a) h

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! ## A zero row, a zero column -/

/-- A given row of a Bernoulli(`p`) matrix is zero with probability
`(1 - p)^{number of columns}`. -/
theorem prob_bernMat_row_false (p : ℝ) (k : ι) :
    prob (bernMat p ι κ) (fun M => M k = fun _ => false) = (1 - p) ^ Fintype.card κ := by
  have h : prob (bernMat p ι κ) (fun M => M k = fun _ => false)
      = prob (bernVec p κ) (fun v => v = fun _ => false) :=
    prob_piW_coord (μ := fun _ : ι => bernVec p κ) (fun _ => Reduction.sum_bernVec p κ) k
      (fun v => v = fun _ => false)
  rw [h, prob_eq_point, bernVec_false]

/-- **TeX 119.** A given column of a Bernoulli(`p`) matrix is zero with
probability `(1 - p)^{number of rows}`. -/
theorem prob_bernMat_col_false (p : ℝ) (j : κ) :
    prob (bernMat p ι κ) (fun M => ∀ i, M i j = false) = (1 - p) ^ Fintype.card ι := by
  have h1 : prob (bernMat p ι κ) (fun M => ∀ i, M i j = false)
      = prob (bernMat p ι κ) (fun M => (fun i => M i j) = fun _ => false) :=
    prob_congr _ fun M => ⟨fun hM => funext hM, fun hM i => congrFun hM i⟩
  have h2 : prob (bernMat p ι κ) (fun M => (fun i => M i j) = fun _ => false)
      = prob (bernMat p κ ι) (fun M' => M' j = fun _ => false) :=
    Reduction.prob_bernMat_swap p fun M' : κ → ι → Bool => M' j = fun _ => false
  rw [h1, h2, prob_bernMat_row_false]

/-! ## Two equal rows, two equal columns -/

/-- Under a product law with identical factors `μ`, two given distinct
coordinates are equal with probability `∑ a, μ a ^ 2`, here in the form
`E μ(ω_l)`. -/
theorem prob_piW_coord_eq {β : Type*} [Fintype β] {μ : β → ℝ} (hμ : ∑ a, μ a = 1) {k l : ι}
    (hkl : k ≠ l) :
    prob (piW fun _ : ι => μ) (fun ω => ω k = ω l)
      = ∑ ω : ι → β, piW (fun _ : ι => μ) ω * μ (ω l) := by
  have h := sum_piW_update (μ := fun _ : ι => μ) k hμ (fun ω => ind (ω k = ω l))
  refine h.trans (sum_congr rfl fun ω _ => ?_)
  congr 1
  show ∑ a, μ a * ind (Function.update ω k a k = Function.update ω k a l) = μ (ω l)
  rw [sum_eq_single (ω l)]
  · rw [Function.update_self, Function.update_of_ne hkl.symm, ind_of (rfl : ω l = ω l), mul_one]
  · intro a _ ha
    rw [Function.update_self, Function.update_of_ne hkl.symm, ind_of_not ha, mul_zero]
  · intro h'
    exact absurd (mem_univ _) h'

omit [DecidableEq κ] in
/-- Every outcome of a Bernoulli(`1/2`) vector has weight `2^{-n}`. -/
theorem bernVec_half (v : κ → Bool) : bernVec (1 / 2) κ v = (1 / 2) ^ Fintype.card κ := by
  have hb : ∀ b : Bool, bern (1 / 2) b = 1 / 2 := by
    intro b
    cases b <;> norm_num [bern]
  calc bernVec (1 / 2) κ v = ∏ i : κ, bern (1 / 2) (v i) := rfl
    _ = ∏ _i : κ, (1 / 2 : ℝ) := prod_congr rfl fun i _ => hb (v i)
    _ = (1 / 2) ^ Fintype.card κ := by rw [prod_const, card_univ]

/-- Two given distinct rows of a Bernoulli(`1/2`) matrix are equal with
probability `(1/2)^{number of columns}`. -/
theorem prob_bernMat_half_rows_eq {k l : ι} (hkl : k ≠ l) :
    prob (bernMat (1 / 2) ι κ) (fun M => M k = M l) = (1 / 2) ^ Fintype.card κ := by
  have h : prob (bernMat (1 / 2) ι κ) (fun M => M k = M l)
      = ∑ M : ι → κ → Bool, bernMat (1 / 2) ι κ M * bernVec (1 / 2) κ (M l) :=
    prob_piW_coord_eq (μ := bernVec (1 / 2) κ) (Reduction.sum_bernVec (1 / 2) κ) hkl
  have h1 : ∑ M : ι → κ → Bool, bernMat (1 / 2) ι κ M = 1 :=
    (isLaw_bernMat (p := 1 / 2) (by norm_num) (by norm_num) ι κ).sum_one
  rw [h]
  calc ∑ M : ι → κ → Bool, bernMat (1 / 2) ι κ M * bernVec (1 / 2) κ (M l)
      = ∑ M : ι → κ → Bool, bernMat (1 / 2) ι κ M * (1 / 2) ^ Fintype.card κ :=
        sum_congr rfl fun M _ => by rw [bernVec_half]
    _ = (1 / 2) ^ Fintype.card κ := by rw [← sum_mul, h1, one_mul]

/-- Two given distinct columns of a Bernoulli(`1/2`) matrix are equal with
probability `(1/2)^{number of rows}`. -/
theorem prob_bernMat_half_cols_eq {j j' : κ} (hjj : j ≠ j') :
    prob (bernMat (1 / 2) ι κ) (fun M => ∀ i, M i j = M i j') = (1 / 2) ^ Fintype.card ι := by
  have h1 : prob (bernMat (1 / 2) ι κ) (fun M => ∀ i, M i j = M i j')
      = prob (bernMat (1 / 2) ι κ) (fun M => (fun i => M i j) = fun i => M i j') :=
    prob_congr _ fun M => ⟨fun hM => funext hM, fun hM i => congrFun hM i⟩
  have h2 : prob (bernMat (1 / 2) ι κ) (fun M => (fun i => M i j) = fun i => M i j')
      = prob (bernMat (1 / 2) κ ι) (fun M' => M' j = M' j') :=
    Reduction.prob_bernMat_swap (1 / 2) fun M' : κ → ι → Bool => M' j = M' j'
  rw [h1, h2, prob_bernMat_half_rows_eq hjj]

end

end

end Tikhomirov.Consequences
