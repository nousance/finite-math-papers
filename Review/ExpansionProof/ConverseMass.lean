module

public import Review.ExpansionProof.ConverseFold

@[expose] public section

/-! # Exact probability cost of a prescribed completion -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Finset Function
open scoped Classical

variable {m l u v : ℕ} {r p q : ℝ}

theorem colMass_duplicate (a : ℕ) (i : Fin u) (y : Word u) :
    colMass r p q (fun k => y (projection a i k)) =
      colMass r p q y * ![r, p, q] (y i) ^ a := by
  rw [colMass, Fin.prod_univ_add]
  simp only [projection_old, projection_new, prod_const, card_univ, Fintype.card_fin, colMass]

/-- Separate the new row strips, column strips and corner. This identity
holds for every law, even if the square has zero mass. -/
theorem weight_duplicate (a b : ℕ) (i : Fin u) (j : Fin v) (x : Sample u v) :
    weight r p q (duplicate a b i j x) =
      colMass r p q (transpose x i)^a * colMass r p q (x j)^b *
      ![r, p, q] (x j i)^(a*b) * weight r p q x := by
  rw [weight, Fin.prod_univ_add]
  have hdup (k : Fin (v+b)) :
      colMass r p q (duplicate a b i j x k) =
        colMass r p q (x (projection b j k)) * ![r, p, q] (x (projection b j k) i)^a :=
    colMass_duplicate _ _ _
  simp only [hdup, projection_old, projection_new,
    prod_const, card_univ, Fintype.card_fin, prod_mul_distrib, prod_pow]
  rw [mul_pow, ← pow_mul]
  unfold weight colMass transpose
  ring

private theorem entry_fair (x : Sample u v) (hx : weight 0 (1/2) (1/2) x ≠ 0)
    (i : Fin u) (j : Fin v) : ![(0:ℝ), 1/2, 1/2] (x j i) = 1/2 := by
  have h : x j i ≠ 0 := by
    intro he
    exact hx (prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) (by rw [he]; rfl)))
  generalize x j i = z at h ⊢
  fin_cases z
  · exact False.elim (h rfl)
  · rfl
  · rfl

theorem weight_duplicate_fair (a b : ℕ) (i : Fin u) (j : Fin v) (x : Sample u v) :
    weight 0 (1/2) (1/2) (duplicate a b i j x) =
      (1/2 : ℝ)^(v*a + u*b + a*b) * weight 0 (1/2) (1/2) x := by
  rw [weight_duplicate]
  by_cases hx : weight 0 (1/2) (1/2) x = 0
  · rw [hx, mul_zero, mul_zero]
  have hr : colMass 0 (1/2) (1/2) (transpose x i) = (1/2 : ℝ)^v := by
    simp only [colMass, transpose, entry_fair x hx, prod_const, card_univ, Fintype.card_fin]
  have hc : colMass 0 (1/2) (1/2) (x j) = (1/2 : ℝ)^u := by
    simp only [colMass, entry_fair x hx, prod_const, card_univ, Fintype.card_fin]
  rw [hr, hc, entry_fair x hx, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]

/-- An injection of the favorable samples with a pointwise weight comparison
gives the same comparison of event masses. -/
theorem prob_lower_of_completion (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {E : Sample u v → Prop} {F : Sample m l → Prop} {K : ℝ}
    {f : Sample u v → Sample m l} (hf : Injective f)
    (he : ∀ x, E x → F (f x))
    (hk : ∀ x, E x → K * weight r p q x ≤ weight r p q (f x)) :
    K * prob r p q E ≤ prob r p q F := by
  rw [prob, prob, ← sum_filter, ← sum_filter, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s := (univ.filter E).image f) ?_ (fun x _ _ => weight_nonneg hr hp hq x))
  · rw [sum_image hf.injOn]
    exact sum_le_sum fun x hx => hk x (mem_filter.mp hx).2
  · exact image_subset_iff.mpr fun x hx => mem_filter.mpr
      ⟨mem_univ _, he x (mem_filter.mp hx).2⟩

end FiniteMath.Boundary.Converse
end
