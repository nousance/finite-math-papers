module

public import Review.CubeSectionThresholdProof.ThresholdBase
public import Review.CubeSectionProof.Levels
public import Mathlib.Tactic

@[expose] public section

/-! # Lemma 2.1: a test with many nonzero coefficients rarely passes

First sentence: with two nonzero coefficients `c i`, `c l`, of the four points obtained from any `x`
by flipping the coordinates `i` and `l`, at most three pass, since the form takes the values
`v, v + a, v + b, v + a + b` with `a, b ≠ 0`. So `4 #pass ≤ 3 · 2^r`. Second sentence: from the
library's `CubeSections.width` (Sperner), `2^r ≤ M #pass` bounds the number of nonzero coefficients
by `4 (2M)^2`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

/-- A value passes a test if it is zero or one. -/
def T (v : ℝ) : Prop := v = 0 ∨ v = 1

/-- `x` passes the test `c₀ + ∑ c i x i ∈ {0, 1}`. -/
def pass {r : ℕ} (c₀ : ℝ) (c : Fin r → ℝ) (x : Fin r → Bool) : Prop :=
  T (c₀ + ∑ i, c i * ((x i).toNat : ℝ))

theorem passCount_eq {r : ℕ} (c₀ : ℝ) (c : Fin r → ℝ) :
    passCount c₀ c = #(univ.filter (pass c₀ c)) := by
  unfold passCount
  congr 1
  ext x
  simp [pass, T]

/-- Four values `v, v + a, v + b, v + a + b` with `a, b ≠ 0` are not all in `{0, 1}`. -/
theorem four_values {v a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : T v) (h2 : T (v + a))
    (h3 : T (v + b)) (h4 : T (v + a + b)) : False := by
  unfold T at *
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;>
    first | exact ha (by linarith) | exact hb (by linarith)

/-- Flipping coordinate `i`. -/
def flip {r : ℕ} (i : Fin r) : (Fin r → Bool) ≃ (Fin r → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by simp
  right_inv x := by simp

theorem flip_apply {r : ℕ} (i : Fin r) (x : Fin r → Bool) :
    flip i x = Function.update x i (!x i) := rfl

theorem lin_update {r : ℕ} (c : Fin r → ℝ) (x : Fin r → Bool) (i : Fin r) (b : Bool) :
    ∑ j, c j * ((Function.update x i b j).toNat : ℝ) =
      ∑ j, c j * ((x j).toNat : ℝ) + c i * ((b.toNat : ℝ) - (x i).toNat) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single i]
  · simp only [Function.update_self]
    ring
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

theorem flip_diff (b : Bool) : ((!b).toNat : ℝ) - b.toNat ≠ 0 := by
  cases b <;> norm_num

/-- Lemma 2.1, first sentence. -/
theorem three_quarters (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ)
    (h : 2 ≤ #(univ.filter fun i => c i ≠ 0)) : (passCount c₀ c : ℝ) ≤ 3/4 * 2^r := by
  obtain ⟨i, hi, l, hl, hil⟩ := one_lt_card.mp h
  simp only [mem_filter, mem_univ, true_and] at hi hl
  have key : ∀ x, (if pass c₀ c x then 1 else 0) + (if pass c₀ c (flip i x) then 1 else 0) +
      (if pass c₀ c (flip l x) then 1 else 0) +
      (if pass c₀ c (flip i (flip l x)) then 1 else 0) ≤ 3 := by
    intro x
    set S := ∑ j, c j * ((x j).toNat : ℝ)
    set a := c i * (((!x i).toNat : ℝ) - (x i).toNat)
    set b := c l * (((!x l).toNat : ℝ) - (x l).toNat)
    have ha : a ≠ 0 := mul_ne_zero hi (flip_diff _)
    have hb : b ≠ 0 := mul_ne_zero hl (flip_diff _)
    have e1 : ∑ j, c j * ((flip i x j).toNat : ℝ) = S + a := by rw [flip_apply, lin_update]
    have e2 : ∑ j, c j * ((flip l x j).toNat : ℝ) = S + b := by rw [flip_apply, lin_update]
    have e3 : ∑ j, c j * ((flip i (flip l x) j).toNat : ℝ) = S + a + b := by
      rw [flip_apply i, lin_update, e2]
      have : (flip l x) i = x i := by rw [flip_apply, Function.update_of_ne hil]
      rw [this]
      ring
    have hnot : ¬ (pass c₀ c x ∧ pass c₀ c (flip i x) ∧ pass c₀ c (flip l x) ∧
        pass c₀ c (flip i (flip l x))) := by
      rintro ⟨h1, h2, h3, h4⟩
      unfold pass at h1 h2 h3 h4
      rw [e1, ← add_assoc] at h2
      rw [e2, ← add_assoc] at h3
      rw [e3, ← add_assoc, ← add_assoc] at h4
      exact four_values ha hb h1 h2 h3 h4
    by_cases h1 : pass c₀ c x <;> by_cases h2 : pass c₀ c (flip i x) <;>
      by_cases h3 : pass c₀ c (flip l x) <;> by_cases h4 : pass c₀ c (flip i (flip l x)) <;>
      simp only [h1, h2, h3, h4, ite_true, ite_false] <;>
      first | omega | exact absurd ⟨h1, h2, h3, h4⟩ hnot
  have hsum : 4 * passCount c₀ c ≤ 3 * 2 ^ r := by
    have e : passCount c₀ c = ∑ x, if pass c₀ c x then 1 else 0 := by
      rw [passCount_eq, card_filter]
    have s1 := Equiv.sum_comp (flip i) fun x => if pass c₀ c x then 1 else 0
    have s2 := Equiv.sum_comp (flip l) fun x => if pass c₀ c x then 1 else 0
    have s3 := Equiv.sum_comp (flip l) fun x => if pass c₀ c (flip i x) then 1 else 0
    calc 4 * passCount c₀ c
        = ∑ x, ((if pass c₀ c x then 1 else 0) + (if pass c₀ c (flip i x) then 1 else 0) +
          (if pass c₀ c (flip l x) then 1 else 0) +
          (if pass c₀ c (flip i (flip l x)) then 1 else 0)) := by
          simp only [sum_add_distrib]
          rw [s3, s1, s2, ← e]
          ring
      _ ≤ ∑ _x : Fin r → Bool, 3 := sum_le_sum fun x _ => key x
      _ = 3 * 2 ^ r := by simp [mul_comm]
  have : (4:ℝ) * passCount c₀ c ≤ 3 * 2 ^ r := by exact_mod_cast hsum
  linarith

/-- The pass count is the number of solutions in the library's form. -/
theorem passCount_solutions {r : ℕ} (c₀ : ℝ) (c : Fin r → ℝ) :
    passCount c₀ c = #(CubeSections.solutions univ (fun _ : Unit => c) (fun _ => c₀)) := by
  rw [passCount_eq]
  have hs : ∀ x : Fin r → Bool, ∑ i, c i * ((x i).toNat : ℝ) =
      ∑ i ∈ univ.filter fun i => x i = true, c i := by
    intro x
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  apply card_nbij' (fun x => univ.filter fun i => x i = true) (fun S i => decide (i ∈ S))
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    rw [mem_coe, CubeSections.mem_solutions]
    refine ⟨subset_univ _, fun _ => ?_⟩
    unfold pass T at hx
    rw [hs] at hx
    exact hx
  · intro S hS
    rw [mem_coe, CubeSections.mem_solutions] at hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    unfold pass T
    rw [hs]
    have : (univ.filter fun i => decide (i ∈ S) = true) = S := by ext; simp
    rw [this]
    exact hS.2 ()
  · intro x _
    funext i
    simp
  · intro S _
    ext
    simp

/-- Lemma 2.1, second sentence, in the form that Theorem 12.3 uses. -/
theorem many_coefficients {α : ℝ} (hα : 0 < α) : ∃ w : ℕ, ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ),
    w < #(univ.filter fun i => c i ≠ 0) → (passCount c₀ c : ℝ) < α * 2^r := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / α)
  refine ⟨4 * (2 * M) ^ 2, fun r c₀ c hw => ?_⟩
  by_contra hge
  push Not at hge
  have hMα : 1 ≤ (M:ℝ) * α := by
    have := (div_lt_iff₀ hα).mp hM
    linarith
  have hd : 2 ^ #(univ : Finset (Fin r)) ≤
      M * #(CubeSections.solutions univ (fun _ : Unit => c) (fun _ => c₀)) := by
    rw [← passCount_solutions, card_univ, Fintype.card_fin]
    have : (2:ℝ) ^ r ≤ M * passCount c₀ c := by
      calc (2:ℝ) ^ r = 1 * 2 ^ r := by ring
        _ ≤ (M * α) * 2 ^ r := by gcongr
        _ = M * (α * 2 ^ r) := by ring
        _ ≤ M * passCount c₀ c := by gcongr
    exact_mod_cast this
  have hb := CubeSections.width hd ()
  have hs : CubeSections.support univ c = univ.filter fun i => c i ≠ 0 := by
    ext i
    simp
  rw [hs] at hb
  omega

/-- Lemma 2.1, as stated in `CubeSectionThresholds`. -/
theorem width_proof :
    (∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ), 2 ≤ #(univ.filter fun i => c i ≠ 0) →
      (passCount c₀ c : ℝ) ≤ 3/4 * 2^r) ∧
    ∀ α : ℝ, 0 < α → ∃ w : ℕ, ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ),
      w < #(univ.filter fun i => c i ≠ 0) → (passCount c₀ c : ℝ) < α * 2^r :=
  ⟨three_quarters, fun _ hα => many_coefficients hα⟩

end FiniteMath.Verification.CubeSectionThresholds.Thr
