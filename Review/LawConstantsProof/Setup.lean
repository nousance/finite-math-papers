module

public import Review.LawConstantsProof.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

/-! The largest atom, `κ`, `σ` and `b_L`. -/

@[expose] public section
noncomputable section
namespace JSS.Constants

open Finset Real

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {x₁ x₂ : ι} {q : ℕ}

theorem le_top (w : ι → ℝ) (x : ι) : w x ≤ ⨆ x, w x := le_ciSup (Set.finite_range w).bddAbove x

theorem sigma_range (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) :
    0 < 2*w x₁*w x₂ ∧ 2*w x₁*w x₂ ≤ 1/2 ∧ w x₁ + w x₂ ≤ 1 := by
  classical
  have h1 := hw x₁
  have h2 := hw x₂
  have h : w x₁ + w x₂ ≤ 1 := by
    rw [← hs,← sum_pair hx]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (hw x).le
  refine ⟨by positivity,?_,h⟩
  nlinarith [sq_nonneg (w x₁ - w x₂)]

theorem top_lt_one (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) : ⨆ x, w x < 1 := by
  have : Nonempty ι := ⟨x₁⟩
  obtain ⟨y,hy⟩ := exists_eq_ciSup_of_finite (f := w)
  rw [← hy]
  obtain ⟨z,hz⟩ : ∃ z, z ≠ y := by
    by_cases h : x₁ = y
    · exact ⟨x₂,fun h' => hx (h.trans h'.symm)⟩
    · exact ⟨x₁,h⟩
  have := (sigma_range hw hs hz).2.2
  linarith [hw z]

theorem top_ge (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) (hq : Fintype.card ι + 2 < q) :
    1/(q:ℝ) ≤ ⨆ x, w x := by
  have : Nonempty ι := ⟨x₁⟩
  have hp : 0 < ⨆ x, w x := (hw x₁).trans_le (le_top w x₁)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : 1 ≤ (Fintype.card ι : ℝ)*⨆ x, w x := by
    calc 1 = ∑ x, w x := hs.symm
      _ ≤ ∑ _x : ι, ⨆ x, w x := sum_le_sum fun x _ => le_top w x
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  rw [div_le_iff₀ hq0,mul_comm]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  exact_mod_cast (by omega : Fintype.card ι ≤ q)

theorem kappa_range (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) (hq : Fintype.card ι + 2 < q) :
    0 < logb q (1/⨆ x, w x) ∧ logb q (1/⨆ x, w x) ≤ 1 ∧
      logb q (1/⨆ x, w x)*log q = log (1/⨆ x, w x) := by
  have hp : 0 < ⨆ x, w x := (hw x₁).trans_le (le_top w x₁)
  have hq1 : (1:ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hl : 0 < log q := log_pos hq1
  have h1 : 1 < 1/⨆ x, w x := by rw [lt_div_iff₀ hp]; linarith [top_lt_one hw hs hx]
  refine ⟨logb_pos hq1 h1,?_,?_⟩
  · rw [logb,div_le_one hl]
    apply log_le_log (by positivity)
    have := top_ge hw hs hx hq
    rw [div_le_iff₀ hp]
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  · rw [logb,div_mul_cancel₀ _ hl.ne']

theorem cos_range (hq : 5 ≤ q) {L : ℕ} (hL : 1 ≤ L) :
    0 < 1 - cos (2*π/(q:ℝ)^L) ∧ 1 - cos (2*π/(q:ℝ)^L) < 1 := by
  have hq1 : (5:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (5:ℝ) ≤ (q:ℝ)^L := hq1.trans (le_self_pow₀ (by linarith) (by omega))
  have h0 : 0 < 2*π/(q:ℝ)^L := by positivity
  have h2 : 2*π/(q:ℝ)^L < π/2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [pi_pos]
  constructor
  · have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h2.le h0
    rw [cos_zero] at this
    linarith
  · have := cos_pos_of_mem_Ioo ⟨by linarith,h2⟩
    linarith

theorem b_range {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/2) (hq : 5 ≤ q) {L : ℕ} (hL : 1 ≤ L) :
    0 < (1 - σ*(1 - cos (2*π/(q:ℝ)^L)))^(1/2 : ℝ) ∧ (1 - σ*(1 - cos (2*π/(q:ℝ)^L)))^(1/2 : ℝ) < 1 := by
  obtain ⟨h1,h2⟩ := cos_range hq hL
  have h3 : 0 < σ*(1 - cos (2*π/(q:ℝ)^L)) := mul_pos hσ h1
  have h4 : σ*(1 - cos (2*π/(q:ℝ)^L)) < 1 := by nlinarith
  exact ⟨rpow_pos_of_pos (by linarith) _,rpow_lt_one (by linarith) (by linarith) (by norm_num)⟩

end JSS.Constants
