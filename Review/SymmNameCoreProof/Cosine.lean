module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # An atom bound modulo a prime: sums of fair bits times the rows of invertible matrices -/

noncomputable section
namespace FiniteMath.SymmName
open Finset

variable {P : ℕ} [Fact P.Prime]

theorem char_sum {ι A : Type*} [AddCommMonoid A] (ψ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem one_dim (h : ℕ) (hP : 2*h < P) :
    ∑ z : ZMod P, ‖1 + (ZMod.stdAddChar z : ℂ)‖^(2*h) = P * (2*h).choose h := by
  have key : ∀ z : ZMod P, ((‖1 + (ZMod.stdAddChar z : ℂ)‖^(2*h) : ℝ) : ℂ) =
      ∑ k ∈ range (2*h+1), ((2*h).choose k : ℂ) * ZMod.stdAddChar ((((k:ℕ):ZMod P) - (h:ZMod P)) * z) := by
    intro z
    have e0 : (ZMod.stdAddChar (-z) : ℂ) * ZMod.stdAddChar z = 1 := by
      rw [← AddChar.map_add_eq_mul]; simp
    have e1 : (starRingEnd ℂ) (ZMod.stdAddChar z : ℂ) = ZMod.stdAddChar (-z) := by
      rw [← AddChar.map_neg_eq_conj]
    have e2 : ((‖1 + (ZMod.stdAddChar z : ℂ)‖^2 : ℝ) : ℂ) =
        ZMod.stdAddChar (-z) * (1 + ZMod.stdAddChar z)^2 := by
      push_cast
      rw [← Complex.mul_conj', map_add, map_one, e1]
      linear_combination (-(ZMod.stdAddChar z:ℂ) - 1) * e0
    rw [pow_mul, Complex.ofReal_pow, e2, mul_pow, ← pow_mul, add_comm (1:ℂ), add_pow, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← mul_assoc,
      ← AddChar.map_add_eq_mul, mul_comm]
    congr 2
    simp only [nsmul_eq_mul]; ring
  have h2 : ((∑ z : ZMod P, ‖1 + (ZMod.stdAddChar z : ℂ)‖^(2*h) : ℝ) : ℂ) =
      ((P * (2*h).choose h : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, sum_congr rfl fun z _ => key z, sum_comm]
    rw [sum_eq_single h]
    · rw [← mul_sum]; simp [ZMod.card, mul_comm]
    · intro k hk hne
      rw [← mul_sum]
      have h3 : ((k:ZMod P) - h) ≠ 0 := by
        rw [sub_ne_zero]
        intro h4
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by simp at hk; omega),
          Nat.mod_eq_of_lt (by omega)] at h4
        exact hne h4
      have h4 := AddChar.sum_mulShift ((k:ZMod P) - h) (ZMod.isPrimitive_stdAddChar P)
      rw [ite_eq_right h3, Nat.cast_zero] at h4
      rw [show ∑ i : ZMod P, (ZMod.stdAddChar (((k:ZMod P) - (h:ZMod P)) * i) : ℂ) = 0 by
        rw [← h4]; exact sum_congr rfl fun x _ => by rw [mul_comm], mul_zero]
    · intro hh; simp at hh; omega
  exact_mod_cast h2

theorem e_dim (h e : ℕ) (hP : 2*h < P) (M : Matrix (Fin e) (Fin e) (ZMod P)) (hM : IsUnit M) :
    ∑ ξ : Fin e → ZMod P, (∏ j, ‖1 + (ZMod.stdAddChar (M j ⬝ᵥ ξ) : ℂ)‖)^(2*h) =
      ((P:ℝ) * (2*h).choose h)^e := by
  have h1 : Function.Bijective M.mulVec := by
    rw [Function.Bijective, Matrix.mulVec_injective_iff_isUnit]
    exact ⟨hM, Matrix.mulVec_surjective_iff_isUnit.2 hM⟩
  have h2 := Function.Bijective.sum_comp h1 fun η : Fin e → ZMod P =>
    (∏ j, ‖1 + (ZMod.stdAddChar (η j) : ℂ)‖)^(2*h)
  rw [← one_dim h hP]
  refine Eq.trans h2 ?_
  simp_rw [← prod_pow]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    (fun _ (z : ZMod P) => ‖1 + (ZMod.stdAddChar z : ℂ)‖^(2*h))]
  simp

/-- The atom bound for `2h` invertible matrices modulo `P`. -/
theorem atom_mod (h e : ℕ) (hh : 0 < h) (hP : 2*h < P)
    (M : Fin (2*h) → Matrix (Fin e) (Fin e) (ZMod P))
    (hM : ∀ a, IsUnit (M a)) (c : Fin e → ZMod P) :
    (univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ p, (if x p then M p.1 p.2 else 0) = c).card ≤ ((2*h).choose h)^e := by
  classical
  have hP0 : (0:ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  set S := univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ p, (if x p then M p.1 p.2 else 0) = c with hS
  have orth : ∀ y : Fin e → ZMod P, ∑ ξ : Fin e → ZMod P, (ZMod.stdAddChar (y ⬝ᵥ ξ) : ℂ) =
      if y = 0 then (P:ℂ)^e else 0 := by
    intro y
    have : ∀ ξ : Fin e → ZMod P, (ZMod.stdAddChar (y ⬝ᵥ ξ) : ℂ) =
        ∏ j, ZMod.stdAddChar (y j * ξ j) := fun ξ => char_sum _ _ _
    simp_rw [this]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
      (fun j (z : ZMod P) => (ZMod.stdAddChar (y j * z) : ℂ))]
    have h1 : ∀ j, ∑ z : ZMod P, (ZMod.stdAddChar (y j * z) : ℂ) = if y j = 0 then (P:ℂ) else 0 := by
      intro j
      have h4 := AddChar.sum_mulShift (y j) (ZMod.isPrimitive_stdAddChar P)
      rw [ZMod.card] at h4
      push_cast at h4
      rw [← h4]
      exact sum_congr rfl fun x _ => by rw [mul_comm]
    simp_rw [h1]
    split_ifs with h0
    · subst h0; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  have h1 : ((S.card : ℂ) * (P:ℂ)^e) = ∑ ξ : Fin e → ZMod P, ZMod.stdAddChar (-(c ⬝ᵥ ξ)) *
      ∏ p : Fin (2*h) × Fin e, (1 + ZMod.stdAddChar (M p.1 p.2 ⬝ᵥ ξ)) := by
    have h2 : ∀ ξ : Fin e → ZMod P, (ZMod.stdAddChar (-(c ⬝ᵥ ξ)) : ℂ) *
        ∏ p : Fin (2*h) × Fin e, (1 + ZMod.stdAddChar (M p.1 p.2 ⬝ᵥ ξ)) =
        ∑ x : Fin (2*h) × Fin e → Bool,
          ZMod.stdAddChar ((∑ p, (if x p then M p.1 p.2 else 0) - c) ⬝ᵥ ξ) := by
      intro ξ
      have h3 : ∀ p : Fin (2*h) × Fin e, (1 + ZMod.stdAddChar (M p.1 p.2 ⬝ᵥ ξ) : ℂ) =
          ∑ b : Bool, ZMod.stdAddChar ((if b then M p.1 p.2 else 0) ⬝ᵥ ξ) := by
        intro p; simp [add_comm]
      simp_rw [h3]
      rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← char_sum, ← AddChar.map_add_eq_mul, sub_dotProduct, sum_dotProduct]
      congr 1; ring
    simp_rw [h2]
    rw [sum_comm]
    simp_rw [orth, sub_eq_zero]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have h2 : (S.card : ℝ) * (P:ℝ)^e ≤ ∑ ξ : Fin e → ZMod P, ∏ a : Fin (2*h),
      ∏ j, ‖1 + (ZMod.stdAddChar (M a j ⬝ᵥ ξ) : ℂ)‖ := by
    have : ‖(S.card : ℂ) * (P:ℂ)^e‖ = (S.card : ℝ) * (P:ℝ)^e := by simp
    rw [← this, h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ξ _ => ?_)
    rw [norm_mul, norm_prod, Fintype.prod_prod_type]
    simp
  have amgm : ∀ F : Fin (2*h) → ℝ, (∀ a, 0 ≤ F a) → ∏ a, F a ≤ (1/(2*h:ℕ):ℝ) * ∑ a, F a^(2*h) := by
    intro F hF
    have hl : ((2*h:ℕ):ℝ) ≠ 0 := by positivity
    have := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin (2*h)))
      (fun _ => (1/(2*h:ℕ):ℝ)) (fun a => F a^(2*h)) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hl])
      (fun a _ => pow_nonneg (hF a) _)
    rw [← mul_sum] at this
    refine le_trans (le_of_eq (prod_congr rfl fun a _ => ?_)) this
    rw [one_div, Real.pow_rpow_inv_natCast (hF a) (by omega)]
  have h3 : (S.card : ℝ) * (P:ℝ)^e ≤ ((P:ℝ) * (2*h).choose h)^e := by
    refine h2.trans ((sum_le_sum fun ξ _ => amgm _ fun a => by positivity).trans ?_)
    rw [← mul_sum, sum_comm]
    simp_rw [e_dim h e hP _ (hM _)]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel (by positivity), one_mul]
  rw [mul_pow, mul_comm] at h3
  have := le_of_mul_le_mul_left h3 (by positivity)
  exact_mod_cast this

end FiniteMath.SymmName
