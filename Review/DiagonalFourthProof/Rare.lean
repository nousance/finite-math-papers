module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Conditioning on a rare event -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset
open scoped Classical

/-- Sum over the thresholds u = 1 + L + j. -/
theorem rare {Ω : Type} (A B : Finset Ω) (hB : B ⊆ A) (hne : B.Nonempty) (V : Ω → ℝ) (ψ : ℝ → ℝ) {K κ : ℝ} (K0 : 0 ≤ K) (κ0 : 0 < κ)
    (ψ0 : ∀ u, 1 ≤ u → 0 < ψ u) (grow : ∀ u t, 1 ≤ u → 1 ≤ t → ψ (t * u) ≤ t ^ 2 * ψ u) (large : ∀ u, 1 ≤ u → κ * u ≤ ψ u)
    (tail : ∀ u, 1 ≤ u → (#(A.filter fun H => ψ u < V H) : ℝ) ≤ K * Real.exp (-u) * #A) :
    ∑ H ∈ B, V H ≤ #B * ((1 + 8 * K) * ψ (1 + Real.log (#A / #B))) := by
  have b0 : (0 : ℝ) < #B := by exact_mod_cast card_pos.2 hne
  have ab : (#B : ℝ) ≤ #A := by exact_mod_cast card_le_card hB
  have a0 : (0 : ℝ) < #A := by linarith
  set L := Real.log (#A / #B) with hL
  have L0 : 0 ≤ L := Real.log_nonneg ((one_le_div b0).2 ab)
  have eL : Real.exp (-L) * #A = #B := by
    rw [Real.exp_neg, hL, Real.exp_log (div_pos a0 b0)]; field_simp
  have base := ψ0 (1 + L) (by linarith)
  -- a last threshold
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ H ∈ B, V H ≤ ψ (1 + L + J) := by
    obtain ⟨J, hJ⟩ := exists_nat_gt ((∑ H ∈ B, |V H|) / κ)
    refine ⟨J, fun H hH => ?_⟩
    have h1 : V H ≤ ∑ H ∈ B, |V H| := (le_abs_self _).trans (single_le_sum (f := fun H => |V H|) (fun _ _ => abs_nonneg _) hH)
    have h2 := large (1 + L + J) (by have : (0 : ℝ) ≤ J := Nat.cast_nonneg J; linarith)
    rw [div_lt_iff₀ κ0] at hJ
    nlinarith
  have pt : ∀ H ∈ B, V H ≤ ψ (1 + L) * (1 + ∑ j ∈ range J, (2 * (j : ℝ) + 3) * (if ψ (1 + L + j) < V H then 1 else 0)) := by
    intro H hH
    by_cases h : V H ≤ ψ (1 + L)
    · have : 0 ≤ ∑ j ∈ range J, (2 * (j : ℝ) + 3) * (if ψ (1 + L + j) < V H then 1 else 0) :=
        sum_nonneg fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
      nlinarith
    -- the least threshold that is large enough
    have ex : ∃ j : ℕ, V H ≤ ψ (1 + L + j) := ⟨J, hJ H hH⟩
    set i := Nat.find ex with hi
    have i1 := Nat.find_spec ex
    have i2 : ∀ j < i, ψ (1 + L + j) < V H := fun j hj => not_le.1 (Nat.find_min ex hj)
    have i3 : i ≤ J := Nat.find_min' ex (hJ H hH)
    have sm : ∀ N : ℕ, ∑ j ∈ range N, (2 * (j : ℝ) + 3) = (N + 1) ^ 2 - 1 := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
    have low : ((i : ℝ) + 1) ^ 2 - 1 ≤ ∑ j ∈ range J, (2 * (j : ℝ) + 3) * (if ψ (1 + L + j) < V H then 1 else 0) := by
      rw [← sm]
      calc _ = ∑ j ∈ range i, (2 * (j : ℝ) + 3) * (if ψ (1 + L + j) < V H then 1 else 0) := by
            apply sum_congr rfl; intro j hj; rw [ite_eq_left (i2 j (mem_range.1 hj)), mul_one]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 i3) fun j _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have g := grow (1 + L) ((1 + L + i) / (1 + L)) (by linarith) ((one_le_div (by linarith)).2 (by linarith))
    rw [div_mul_cancel₀ _ (by linarith : 1 + L ≠ 0)] at g
    have q : ((1 + L + i) / (1 + L)) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc V H ≤ ψ (1 + L + i) := i1
      _ ≤ _ := g
      _ ≤ ((i : ℝ) + 1) ^ 2 * ψ (1 + L) := mul_le_mul_of_nonneg_right q base.le
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) base.le
  have cnt : ∀ j : ℕ, ∑ H ∈ B, (if ψ (1 + L + j) < V H then (1 : ℝ) else 0) ≤ K * Real.exp (-(1 + j)) * #B := by
    intro j
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h1 : (#(B.filter fun H => ψ (1 + L + j) < V H) : ℝ) ≤ #(A.filter fun H => ψ (1 + L + j) < V H) := by
      exact_mod_cast card_le_card (filter_subset_filter _ hB)
    have h2 := tail (1 + L + j) (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [← eL, show -(1 + L + (j : ℝ)) = -(1 + j) + -L by ring, Real.exp_add]; ring
  have ser : ∀ N : ℕ, ∑ j ∈ range N, (2 * (j : ℝ) + 3) * Real.exp (-(1 + j)) ≤ 8 - (2 * N + 5) * 2 * Real.exp (-(N : ℝ)) * (1 / 2) := by
    intro N; induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_range_succ]
      have e1 : Real.exp (-(N : ℝ)) = Real.exp 1 * Real.exp (-(1 + (N : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(((N + 1 : ℕ) : ℝ))) = Real.exp (-(1 + (N : ℝ))) := by congr 1; push_cast; ring
      rw [e1] at ih
      rw [e2]
      have x0 := Real.exp_pos (-(1 + (N : ℝ)))
      have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      push_cast
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2 * (N : ℝ) + 5 by linarith) x0.le) (sub_nonneg.2 h2)]
  calc _ ≤ ∑ H ∈ B, ψ (1 + L) * (1 + ∑ j ∈ range J, (2 * (j : ℝ) + 3) * (if ψ (1 + L + j) < V H then 1 else 0)) := sum_le_sum pt
    _ = ψ (1 + L) * (#B + ∑ j ∈ range J, (2 * (j : ℝ) + 3) * ∑ H ∈ B, (if ψ (1 + L + j) < V H then (1 : ℝ) else 0)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
        simp only [mul_sum]
    _ ≤ ψ (1 + L) * (#B + ∑ j ∈ range J, (2 * (j : ℝ) + 3) * (K * Real.exp (-(1 + j)) * #B)) := by
        apply mul_le_mul_of_nonneg_left _ base.le
        gcongr with j _
        exact cnt j
    _ = ψ (1 + L) * (#B * (1 + K * ∑ j ∈ range J, (2 * (j : ℝ) + 3) * Real.exp (-(1 + j)))) := by
        have : ∀ j : ℕ, (2 * (j : ℝ) + 3) * (K * Real.exp (-(1 + j)) * #B) = #B * K * ((2 * (j : ℝ) + 3) * Real.exp (-(1 + j))) := fun j => by ring
        rw [sum_congr rfl fun j _ => this j, ← mul_sum]; ring
    _ ≤ ψ (1 + L) * (#B * (1 + K * 8)) := by
        apply mul_le_mul_of_nonneg_left _ base.le
        apply mul_le_mul_of_nonneg_left _ b0.le
        have := ser J
        have x0 : 0 ≤ (2 * (J : ℝ) + 5) * 2 * Real.exp (-(J : ℝ)) * (1 / 2) := by positivity
        nlinarith
    _ = _ := by ring

end DiagonalFourth
