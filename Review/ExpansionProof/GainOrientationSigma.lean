module

public import Review.ExpansionProof.GainCorrection

@[expose] public section

/-!
# Conditional correlations on a signed copy system

Accepted fair signs are exactly one free bit per block. Distinct blocks
have zero conditional correlation, and within one block the two fixed
orientations determine the correlation. Diagonal removal then gives a
sum of squared block imbalances minus the corresponding block sizes.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Function Expansion
open FiniteMath.Review.ExpansionGeometry (switchAt)
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k)

theorem duplicate_injective : Injective C.duplicate := by
  intro x y h
  funext j
  simpa [duplicate, C.orient_rep, C.block_rep] using congrFun h (C.rep j)

theorem sum_accepted_copy (f : (Fin m → Bool) → ℝ) :
    ∑ y ∈ accepted C.space, f y = ∑ x, f (C.duplicate x) := by
  have he : univ.image C.duplicate = accepted C.space := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      rw [mem_accepted, C.signs_duplicate]
      exact ⟨_, rfl⟩
    · rw [C.card, card_image_of_injective _ C.duplicate_injective, card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← he, sum_image C.duplicate_injective.injOn]

private theorem sum_sign_cross {u v : Fin k} (h : u ≠ v) :
    (∑ x : Fin k → Bool, sign (x u) * sign (x v)) = 0 := by
  have hinv : Involutive (switchAt u) := by
    intro x
    funext j
    by_cases hj : j = u <;> simp [switchAt, hj]
  let e := hinv.toPerm (switchAt u)
  have hneg (x : Fin k → Bool) : sign (e x u) * sign (e x v) = -(sign (x u) * sign (x v)) := by
    change sign (switchAt u x u) * sign (switchAt u x v) = _
    simp only [switchAt, h.symm, ite_false, ite_true]
    cases x u <;> cases x v <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  have he := Equiv.sum_comp e (fun x => sign (x u) * sign (x v))
  simp only [hneg, sum_neg_distrib] at he
  linarith

def correlation (i j : Fin m) : ℝ :=
  if C.block i = C.block j then sign (C.orient i) * sign (C.orient j) else 0

theorem conditional_sign_product (i j : Fin m) :
    (∑ y ∈ accepted C.space, signs y i * signs y j) / (accepted C.space).card =
      C.correlation i j := by
  rw [C.sum_accepted_copy, C.card]
  simp only [C.signs_duplicate, lift_apply, Nat.cast_pow, Nat.cast_ofNat]
  simp only [signs, comp_apply]
  have he (x : Fin k → Bool) :
      sign (C.orient i) * sign (x (C.block i)) * (sign (C.orient j) * sign (x (C.block j))) =
        sign (C.orient i) * sign (C.orient j) * (sign (x (C.block i)) * sign (x (C.block j))) := by
    ring
  simp only [he, ← mul_sum]
  by_cases h : C.block i = C.block j
  · simp only [correlation, h, ite_true, sign_mul_self, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    field_simp
  · rw [sum_sign_cross h]
    simp [correlation, h]

theorem correlation_symm (i j : Fin m) : C.correlation i j = C.correlation j i := by
  unfold correlation
  simp only [eq_comm, mul_comm]

theorem sigma_triangle :
    sigma C.space = 4 * ∑ i, ∑ j with i < j, C.correlation i j := by
  rw [sigma_eq_sum]
  simp_rw [C.conditional_sign_product]
  have hz (i j : Fin m) (h : i < j) (hi : i ∉ active C.space ∨ j ∉ active C.space) :
      C.correlation i j = 0 := by
    unfold correlation
    refine ite_eq_right fun e => ?_
    exact hi.elim (fun hn => hn (C.active_copy_iff.mpr ⟨j, e.symm, h.ne'⟩))
      (fun hn => hn (C.active_copy_iff.mpr ⟨i, e, h.ne⟩))
  congr 1
  calc
    _ = ∑ i ∈ active C.space, ∑ j with i < j, C.correlation i j := by
      refine sum_congr rfl fun i _ => sum_subset (filter_subset_filter _ (subset_univ _)) ?_
      intro j hj hn
      exact hz i j (mem_filter.mp hj).2
        (Or.inr fun he => hn (mem_filter.mpr ⟨he, (mem_filter.mp hj).2⟩))
    _ = _ := sum_subset (subset_univ _) fun i _ hi =>
      sum_eq_zero fun j hj => hz i j (mem_filter.mp hj).2 (Or.inl hi)

private theorem triangle_diagonal :
    2 * (∑ i, ∑ j with i < j, C.correlation i j) + m =
      ∑ i, ∑ j, C.correlation i j := by
  have hd : (m : ℝ) = ∑ i : Fin m, ∑ j : Fin m, if i = j then (1:ℝ) else 0 := by simp
  rw [two_mul, hd]
  simp only [sum_filter]
  conv => lhs; lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h, correlation]
  · simp [h, h.ne', h.not_gt, C.correlation_symm j i]

private theorem sum_correlation :
    (∑ i, ∑ j, C.correlation i j) =
      ∑ b, (∑ i ∈ C.labels b, sign (C.orient i))^2 := by
  rw [← sum_fiberwise univ C.block]
  refine sum_congr rfl fun b _ => ?_
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hb := (mem_filter.mp hi).2
  rw [labels, sum_filter]
  exact sum_congr rfl fun j _ => by simp only [correlation, hb, eq_comm]

theorem copy_sigma :
    sigma C.space = 2 * ∑ b, ((∑ i ∈ C.labels b, sign (C.orient i))^2 - (C.size b : ℝ)) := by
  have ht := C.triangle_diagonal
  rw [C.sum_correlation] at ht
  have hs : ∑ b, (C.size b : ℝ) = m := by exact_mod_cast Sixth.Triples.sum_size C
  rw [C.sigma_triangle, sum_sub_distrib, hs]
  linarith

theorem extra_sigma {V : Space m} (hV : V ∈ C.extra) :
    sigma V = 2 * ∑ b, ((∑ i ∈ C.labels b, sign (C.orient i))^2 - (C.size b : ℝ)) := by
  rw [sigma, C.extra_active hV, C.extra_accepted hV]
  exact C.copy_sigma

end FiniteMath.Boundary.Core.SignedCopy
end
