module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic

public import Review.ExpansionReduceProof.Final

@[expose] public section

/-! # The reduction theorem step by step: square exclusion, overlaps and the union

The proofs are in `Review.ExpansionReduceProof`. The theorem `reduction` is derived from the steps of this
file and of `Review.ExpansionReduceSteps`, not from the other proof in `Review.ExpansionTermsReduction`. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSquare

open Finset Filter Module Topology Matrix ExpansionTermsReduction ExpansionReduceSteps
open scoped Classical ENNReal

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

/-! ## A relation on few indices -/

/-- The pivot bound for a span: a random row lies in the span of `k` given vectors with probability at
most `p^(n - k)`. -/
theorem span_cost {ρ δ : ℝ} (h : IsLaw ρ δ) (g : Fin k → Fin n → ℝ) :
    (∑ y : Fin n → Fin 3, if (fun i => letter (y i)) ∈ Submodule.span ℝ (Set.range g) then
      ∏ i, entry ρ δ (y i) else 0) ≤ atom ρ δ ^ (n - k) := by
  exact span_wm h g

#print axioms span_cost

/-- Row `i` is deleted, and it occurs in a short relation. The increasing map `e` lists the other rows.
They have no listed left witness for `d - 1`. -/
theorem short_unlisted (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
      ∃ (i : Fin n) (e : Fin (n - 1) ↪o Fin n) (T : Finset (Fin n)) (c : Fin n → ℝ),
        (∀ r, e r ≠ i) ∧ T.card ≤ 8 * (d - 1) ∧ c i ≠ 0 ∧ Relation T (real x) c ∧
          ¬ HasListed θ (d - 1) ((real x).submatrix e id)}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  exact (short_unlisted_rate h hd hθ).base (mul_nonneg (by linarith) (by positivity)) fun n =>
    pr_nonneg (h.law n) _

#print axioms short_unlisted

/-- If the other rows have a listed left witness, then a set of at most `16 (d - 1)` rows has `d`
independent relations. -/
theorem short_listed (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {A : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    {e : Fin (n - 1) ↪o Fin n} {T : Finset (Fin n)} {c : Fin n → ℝ} (he : ∀ r, e r ≠ i)
    (hT : T.card ≤ 8 * (d - 1)) (hi : c i ≠ 0) (hc : Relation T A c)
    (hW : HasListed θ (d - 1) (A.submatrix e id)) :
    ∃ S : Finset (Fin n), S.card ≤ 16 * (d - 1) ∧ headRank S A + d ≤ S.card := by
  exact short_listed_gen (by omega) hθ (e := e.toEmbedding) he hT hi hc hW

#print axioms short_listed

/-- The rank event with a short relation between rows and without a listed left witness. By
transposition the bound holds for columns as well. -/
theorem short_case (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ HasListed θ d (real x) ∧
      Short d (real x)}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) ∧
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ HasListed θ d (real x)ᵀ ∧
      Short d (real x)ᵀ}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  have hB : 0 ≤ θ * (1/2) ^ d := mul_nonneg (by linarith) (by positivity)
  exact ⟨(short_rate h hd hθ).base hB fun n => pr_nonneg (h.law n) _,
    (short_rate_transpose h hd hθ).base hB fun n => pr_nonneg (h.law n) _⟩

#print axioms short_case

/-! ## No short relation -/

/-- The rank event with an incompressible unit vector in the right kernel, without a short relation
between rows. The base does not depend on `α` and `ν`. -/
theorem right_normal (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {α ν : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
      ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ real x *ᵥ v = 0}) ≤
        ENNReal.ofReal (θ * (1/2) ^ (d - 1) * (1/2)) := by
  exact (right_normal_rate h hd hθ hα hα' hν hν').base
    (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)) fun n => pr_nonneg (h.law n) _

#print axioms right_normal

/-- The rank event without incompressible unit vectors in the kernels. -/
theorem no_normal (h : Regime ρ δ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀, ∀ᶠ n : ℕ in atTop,
      pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
        (∀ u, norm₂ u = 1 → u ᵥ* real x = 0 → Compressible α ν u) ∧
        ∀ v, norm₂ v = 1 → real x *ᵥ v = 0 → Compressible α ν v} ≤ (((1/2) ^ d) ^ 2 + ε) ^ n := by
  exact no_normal_ev h d hε

#print axioms no_normal

/-- The rank event without a short relation on either side. -/
theorem long_case (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
      ¬ Short d (real x)ᵀ}) ≤ ENNReal.ofReal (max (θ * (1/2) ^ (d - 1) * (1/2)) (((1/2) ^ d) ^ 2)) := by
  exact (long_rate h hd hθ).base (le_max_of_le_right (by positivity)) fun n => pr_nonneg (h.law n) _

#print axioms long_case

/-- Square exclusion. -/
theorem square_residual (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | Residual θ d (real x)}) ≤
      ENNReal.ofReal (θ * (1/2) ^ d) := by
  exact (square_rate h hd hθ).base (mul_nonneg (by linarith) (by positivity)) fun n =>
    pr_nonneg (h.law n) _

#print axioms square_residual

/-! ## Counting the union -/

/-- A witness forces the rank event and has probability `h_n(H)^n`. -/
theorem witness_mass (ρ δ : ℝ) (H : Relations m) :
    (∀ A : Matrix (Fin m) (Fin n) ℝ, Witness H A → A.rank + finrank ℝ H ≤ m) ∧
      pr ρ δ {x : Draw m n | Witness H (real x)} = mass ρ δ H ^ n := by
  exact ⟨fun A hA => hA.rank, witness_pr ρ δ H⟩

#print axioms witness_mass

/-- Two witnesses on one side. -/
theorem same_side {ρ δ : ℝ} (h : IsLaw ρ δ) {H H' : Relations m} (hH : finrank ℝ H = d)
    (hH' : finrank ℝ H' = d) (hne : H ≠ H') :
    pr ρ δ {x : Draw m n | Witness H (real x) ∧ Witness H' (real x)} ≤ atom ρ δ ^ ((d + 1) * n) := by
  exact same_side_le h hH hH' hne

#print axioms same_side

/-- The number of listed spaces is polynomial in the number of rows. -/
theorem listed_count (d : ℕ) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    ∃ C : ℕ, ∀ m, (listed θ m d).Finite ∧ (listed θ m d).ncard ≤ C * (m + 1) ^ (8 * d) := by
  obtain ⟨C, hC⟩ := listed_card hθ d
  refine ⟨C, fun m => ⟨listed_finite hθ m d, ?_⟩⟩
  rw [Set.ncard_eq_toFinset_card _ (listed_finite hθ m d)]
  exact hC m

#print axioms listed_count

/-- Two witnesses on opposite sides, summed over all pairs. -/
theorem opposite_sides (h : Regime ρ δ) (d : ℕ) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => ∑ᶠ H ∈ listed θ n d, ∑ᶠ H' ∈ listed θ n d,
      pr (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ}) ≤
        ENNReal.ofReal (((1/2) ^ d) ^ 2) := by
  have h1 : (fun n => ∑ᶠ H ∈ listed θ n d, ∑ᶠ H' ∈ listed θ n d,
      pr (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ}) =
      fun n => ∑ H ∈ L hθ n d, ∑ H' ∈ L hθ n d,
        pr (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ} := by
    funext n
    rw [finsum_L hθ]
    exact sum_congr rfl fun H _ => finsum_L hθ _ _ _
  rw [h1]
  exact (opposite_rate h d hθ).base (by positivity) fun n =>
    sum_nonneg fun H _ => sum_nonneg fun H' _ => pr_nonneg (h.law n) _

#print axioms opposite_sides

/-- The first two Bonferroni bounds. Each pair of events occurs twice in the double sum. -/
theorem bonferroni {ρ δ : ℝ} (h : IsLaw ρ δ) {ι : Type} (S : Finset ι) (E : ι → Set (Draw m n)) :
    ∑ i ∈ S, pr ρ δ (E i) -
        (1/2) * ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) ≤
      pr ρ δ {x | ∃ i ∈ S, x ∈ E i} ∧
    pr ρ δ {x | ∃ i ∈ S, x ∈ E i} ≤ ∑ i ∈ S, pr ρ δ (E i) := by
  exact ⟨pr_bonferroni h S E, pr_exists_sum h S E⟩

#print axioms bonferroni

/-- The tail at the next defect. -/
theorem next_defect {j d : ℕ} (hreg : 1 ≤ j ∧ 1 ≤ d ∨ j = 0 ∧ 2 ≤ d) (h : Regime ρ δ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + (d + 1) ≤ n - j}) ≤
      ENNReal.ofReal ((1/2) ^ (d + 1)) := by
  have hrate : Rate ((1/2) ^ (d + 1)) fun n => pr (ρ n) (δ n)
      {x : Draw (n - j) n | (real x).rank + (d + 1) ≤ n - j} := by
    rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact tail_rate (a := 1) (Or.inl ⟨h1, h2, rfl⟩) h
    · exact tail_rate (a := 2) (Or.inr ⟨h1, h2, rfl⟩) h
  exact hrate.base (by positivity) fun n => pr_nonneg (h.law n) _

#print axioms next_defect

/-- The reduction theorem, from the steps above. The constant `a` is 1 for `j ≥ 1` and 2 for square
matrices with `d ≥ 2`. -/
theorem reduction {j d : ℕ} {a θ : ℝ}
    (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2) (hθ : 1/2 ≤ θ) (h : Regime ρ δ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤ ENNReal.ofReal (θ * (1/2) ^ d) ∧
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤
      ENNReal.ofReal (θ * (1/2) ^ d) := by
  have hB : 0 ≤ θ * (1/2) ^ d := mul_nonneg (by linarith) (by positivity)
  constructor
  · refine base_le hB fun c hc => ?_
    filter_upwards [expansion_rate hreg hθ h c hc] with n hn
    rwa [finsum_L hθ]
  · refine base_le hB fun c hc => ?_
    filter_upwards [exact_rate hreg hθ h c hc] with n hn
    rwa [finsum_L hθ]

#print axioms reduction

end FiniteMath.Verification.ExpansionReduceSquare
end
