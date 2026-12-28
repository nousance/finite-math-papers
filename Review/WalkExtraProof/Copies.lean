module

public import Review.WalkExtraProof.EqualRow

@[expose] public section

/-! # Independent copies of one row -/

noncomputable section
namespace FiniteMath.WalkExtra

open Finset
open scoped Classical
open LazyWalk (Bit Step sign jump weight signMass lazyMass)

def copies (k n : ℕ) : Matrix (Fin k) (Fin k × Fin n) ℚ :=
  Matrix.of fun i j => if i = j.1 then 1 else 0

theorem copies_rank (k : ℕ) {n : ℕ} (hn : 0 < n) : (copies k n).rank = k := by
  have hs : (copies k n).submatrix id (fun i => (i, ⟨0, hn⟩)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rfl
  have h := Matrix.rank_submatrix_le (copies k n) id (fun i => (i, (⟨0, hn⟩ : Fin n)))
  rw [hs, Matrix.rank_one, Fintype.card_fin] at h
  exact le_antisymm ((Matrix.rank_le_card_height _).trans (Fintype.card_fin k).le) h

private theorem copies_event {D : Type} (k n : ℕ) (v : D → ℤ) (x : Fin k × Fin n → D) :
    (copies k n).mulVec (fun i => (v (x i) : ℚ)) = 0 ↔
      ∀ i, (ones n).mulVec (fun j => (v (x (i, j)) : ℚ)) = 0 := by
  simp only [funext_iff]
  refine forall_congr' fun i => ?_
  have hs : ∑ i', ∑ j, (if i = i' then (v (x (i', j)) : ℚ) else 0) = ∑ j, (v (x (i, j)) : ℚ) := by
    rw [sum_eq_single i]
    · simp
    · intro i' _ hne; simp [Ne.symm hne]
    · simp
  simp [Matrix.mulVec, dotProduct, copies, ones, Fintype.sum_prod_type, hs]

private theorem copies_product {D : Type} [Fintype D] (k n : ℕ) (w : D → ℝ) (v : D → ℤ) :
    (∑ x : Fin k × Fin n → D, (∏ i, w (x i)) *
      if (copies k n).mulVec (fun i => (v (x i) : ℚ)) = 0 then 1 else 0) =
    (∑ y : Fin n → D, (∏ i, w (y i)) *
      if (ones n).mulVec (fun i => (v (y i) : ℚ)) = 0 then 1 else 0)^k := by
  let g : (Fin n → D) → ℝ := fun y => (∏ i, w (y i)) *
    if (ones n).mulVec (fun i => (v (y i) : ℚ)) = 0 then 1 else 0
  calc
    _ = ∑ x : Fin k × Fin n → D, ∏ i, g (Equiv.curry (Fin k) (Fin n) D x i) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g, prod_mul_distrib, Fintype.prod_prod_type, copies_event]
      congr 1
      by_cases h : ∀ i, (ones n).mulVec (fun j => (v (x (i, j)) : ℚ)) = 0
      · rw [ite_eq_left h]
        exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    _ = ∑ y : Fin k → Fin n → D, ∏ i, g (y i) :=
      (Equiv.curry (Fin k) (Fin n) D).sum_comp fun y => ∏ i, g (y i)
    _ = _ := by
      rw [← Fintype.prod_sum (fun _ : Fin k => g), prod_const, card_univ, Fintype.card_fin]

theorem copies_lazy (p : ℝ) (k n : ℕ) :
    lazyMass p (copies k n) = lazyMass p (ones n)^k := by
  have h := copies_product k n (weight p) jump
  unfold lazyMass
  convert! h using 3
  all_goals first
    | (congr 1; exact Subsingleton.elim _ _)
    | (split <;> rfl)

theorem copies_sign (k n : ℕ) : signMass (copies k n) 0 = signMass (ones n) 0^k := by
  have h := copies_product k n (fun _ : Bit => (1:ℝ)) sign
  simp only [prod_const_one, one_mul] at h
  unfold signMass
  rw [div_pow, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm k n, pow_mul]
  congr 1
  convert! h using 3
  all_goals first
    | (congr 1; exact Subsingleton.elim _ _)
    | (split <;> rfl)

end FiniteMath.WalkExtra
