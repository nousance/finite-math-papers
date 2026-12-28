module

public import Review.ExpansionProof.LiftGainPlace

@[expose] public section

/-!
# Pair correlations under placement

There is no order assumption on the bijection to the selected labels.
A symmetric sum over distinct ordered pairs is therefore used before
restriction to the original coordinates.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Place

open Core Finset
open scoped Classical

variable {m s : ℕ} {I : Finset (Fin m)} (h : I.card = s) (U : Space s)

theorem sum_accepted_inflate (f : (Fin s → Bool) → ℝ) :
    ∑ x ∈ accepted (inflate h U), f (signCoords (labels h) x).1 =
      (∑ y ∈ accepted U, f y) * 2^(m-s) := by
  have he : ∑ x ∈ accepted (inflate h U), f (signCoords (labels h) x).1 =
      ∑ y ∈ (accepted U ×ˢ accepted (⊤ : Space (m-s))), f y.1 :=
    sum_equiv (signCoords (labels h)) (fun _ => mem_accepted_join (labels h) U ⊤)
      (fun _ _ => rfl)
  rw [he,sum_product,sum_mul]
  apply sum_congr rfl
  intro x _
  change (∑ _ ∈ accepted (⊤ : Space (m-s)), f x) = _
  rw [sum_const,nsmul_eq_mul,card_top]
  push_cast
  ring

private theorem double_sum {k : ℕ} (S : Finset (Fin k)) (v : Fin k → ℝ) :
    2 * (∑ i ∈ S, ∑ j ∈ S with i < j, v i * v j) =
      ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then v i * v j else 0 := by
  simp only [sum_filter]
  rw [two_mul]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt,mul_comm]

private theorem pairs_inflate (x : Fin m → Bool) :
    (∑ i ∈ active (inflate h U), ∑ j ∈ active (inflate h U) with i < j,
      signs x i * signs x j) =
    ∑ i ∈ active U, ∑ j ∈ active U with i < j,
      signs (signCoords (labels h) x).1 i * signs (signCoords (labels h) x).1 j := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [double_sum,double_sum,sum_active_inflate]
  apply sum_congr rfl
  intro i _
  rw [sum_active_inflate]
  apply sum_congr rfl
  intro j _
  simp only [ne_eq,(labels h).injective.eq_iff,Sum.inl.injEq]
  rfl

@[simp] theorem sigma_inflate : sigma (inflate h U) = sigma U := by
  let f := fun y : Fin s → Bool =>
    ∑ i ∈ active U, ∑ j ∈ active U with i < j, signs y i * signs y j
  rw [sigma,card_inflate,sum_congr rfl (fun x _ => pairs_inflate h U x)]
  change 4 * (∑ x ∈ accepted (inflate h U), f (signCoords (labels h) x).1) / _ = _
  rw [sum_accepted_inflate,← mul_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_mul_right _ _ (by positivity)]
  rfl

theorem sigma_shrink (V : Space m) (ha : active V ⊆ I) : sigma (shrink h V) = sigma V := by
  rw [← sigma_inflate h,inflate_shrink h V ha]

end FiniteMath.Boundary.Expansion.Place
end
