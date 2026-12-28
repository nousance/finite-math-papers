module

public import Review.LawProperProof.Explicit

/-! Finite exposure of a row and column meeting at an unused corner.
The product of the two conditional probabilities is bounded by the mean
of their squares. After transposition the two squares have the same sum,
which is an event on a taller rectangle. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset JSS.Sparse
open scoped Classical

variable {m n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

def addRow (y : Fin n → ι) (B : Matrix (Fin m) (Fin n) ι) : Matrix (Fin (m+1)) (Fin n) ι :=
  Matrix.of (Fin.cons (α := fun _ => Fin n → ι) y (fun i => B i))

@[simp] theorem addRow_zero (y : Fin n → ι) (B : Matrix (Fin m) (Fin n) ι) (j : Fin n) :
    addRow y B 0 j = y j := by simp [addRow]

@[simp] theorem addRow_succ (y : Fin n → ι) (B : Matrix (Fin m) (Fin n) ι)
    (i : Fin m) (j : Fin n) : addRow y B i.succ j = B i j := by simp [addRow]

def rowWeight (w : ι → ℝ) (y : Fin n → ι) : ℝ := ∏ i, w (y i)

theorem rowWeight_pos (hw : ∀ i, 0 < w i) (y : Fin n → ι) :
    0 < rowWeight w y := prod_pos fun _ _ => hw _

theorem weight_addRow (w : ι → ℝ) (y : Fin n → ι) (B : Matrix (Fin m) (Fin n) ι) :
    weight w (addRow y B) = rowWeight w y * weight w B := by
  rw [weight, Fin.prod_univ_succ]
  simp only [addRow_zero, addRow_succ]
  rfl

theorem sum_rows {R : Type} [AddCommMonoid R] (f : Matrix (Fin (m+1)) (Fin n) ι → R) :
    ∑ X, f X = ∑ B : Matrix (Fin m) (Fin n) ι, ∑ y, f (addRow y B) := by
  rw [sum_comm (s := (univ : Finset (Matrix (Fin m) (Fin n) ι))), ← Fintype.sum_prod_type']
  let e : (Fin n → ι) × Matrix (Fin m) (Fin n) ι ≃ Matrix (Fin (m+1)) (Fin n) ι :=
    ((Equiv.prodCongr (Equiv.refl _) Matrix.of.symm).trans
      (Fin.consEquiv fun _ : Fin (m+1) => Fin n → ι)).trans Matrix.of
  exact (e.sum_comp f).symm

theorem sum_transposed {R : Type} [AddCommMonoid R] (f : Matrix (Fin m) (Fin n) ι → R) :
    ∑ X, f X = ∑ Y : Matrix (Fin n) (Fin m) ι, f Yᵀ := by
  let e : Matrix (Fin n) (Fin m) ι ≃ Matrix (Fin m) (Fin n) ι :=
    ⟨transpose, transpose, transpose_transpose, transpose_transpose⟩
  exact (e.sum_comp f).symm

theorem weight_transposed (w : ι → ℝ) (X : Matrix (Fin m) (Fin n) ι) :
    weight w Xᵀ = weight w X := prod_comm

def hit (w : ι → ℝ) (P : (Fin n → ι) → Prop) : ℝ :=
  ∑ y, if P y then rowWeight w y else 0

theorem mass_addRow (w : ι → ℝ) (E : Matrix (Fin (m+1)) (Fin n) ι → Prop) :
    mass w E = ∑ B : Matrix (Fin m) (Fin n) ι, weight w B * hit w (fun y => E (addRow y B)) := by
  rw [mass,sum_rows]
  apply sum_congr rfl
  intro B _
  simp only [hit,sum_mul,ite_mul,zero_mul,weight_addRow,mul_comm (weight w B)]

theorem two_rows (hw : ∀ i, 0 < w i)
    (P : Matrix (Fin m) (Fin n) ι → (Fin n → ι) → Prop)
    (D : Matrix (Fin (m+2)) (Fin n) ι → Prop)
    (hD : ∀ B x y, P B x → P B y → D (addRow y (addRow x B))) :
    ∑ B, weight w B * hit w (P B)^2 ≤ mass w D := by
  rw [mass_addRow,sum_rows]
  apply sum_le_sum
  intro B _
  rw [sq,hit,sum_mul,mul_sum]
  apply sum_le_sum
  intro x _
  rw [weight_addRow,hit,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  have hn : 0 ≤ rowWeight w x * weight w B *
      (if D (addRow y (addRow x B)) then rowWeight w y else 0) :=
    mul_nonneg (mul_nonneg (rowWeight_pos hw _).le (weight_pos hw _).le)
      (ite_nonneg (rowWeight_pos hw _).le le_rfl)
  by_cases hx : P B x
  · by_cases hy : P B y
    · simp only [hx,hy,hD B x y hx hy,ite_true]
      exact le_of_eq (by ring)
    · simpa only [hy,ite_false,mul_zero] using hn
  · simpa only [hx,ite_false,zero_mul,mul_zero] using hn

/-- Ignore the corner and use only the two strip conditions. -/
theorem two_strips (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (E : Matrix (Fin (n+1)) (Fin (n+1)) ι → Prop)
    (P : Matrix (Fin n) (Fin n) ι → (Fin n → ι) → Prop)
    (hE : ∀ B x y (c : ι), E (addRow (Fin.cons c x) (addRow y Bᵀ)ᵀ) → P B x ∧ P Bᵀ y) :
    mass w E ≤ ∑ B, weight w B * (hit w (P B) * hit w (P Bᵀ)) := by
  rw [mass,sum_rows,sum_transposed,sum_rows]
  have tr : (∑ B, weight w B * (hit w (P B) * hit w (P Bᵀ))) =
      ∑ B, weight w Bᵀ * (hit w (P Bᵀ) * hit w (P B)) := by
    rw [sum_transposed]
    simp only [transpose_transpose]
  rw [tr]
  apply sum_le_sum
  intro B _
  rw [mul_comm (hit w (P Bᵀ)),hit,sum_mul,mul_sum]
  apply sum_le_sum
  intro y _
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => ι).sum_comp, Fintype.sum_prod_type,sum_comm,
    hit,mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  have hm : ∑ c, w c * (weight w Bᵀ *
      ((if P B y then rowWeight w y else 0) * (if P Bᵀ x then rowWeight w x else 0))) =
      weight w Bᵀ * ((if P B y then rowWeight w y else 0) *
        (if P Bᵀ x then rowWeight w x else 0)) := by rw [← sum_mul,hs,one_mul]
  rw [← hm]
  apply sum_le_sum
  intro c _
  change (if E (addRow (Fin.cons c x) (addRow y B)ᵀ) then
    weight w (addRow (Fin.cons c x) (addRow y B)ᵀ) else 0) ≤ _
  by_cases h : E (addRow (Fin.cons c x) (addRow y B)ᵀ)
  ·   rw [ite_eq_left h]
      obtain ⟨hx,hy⟩ := hE Bᵀ x y c (by simpa only [transpose_transpose] using h)
      rw [transpose_transpose] at hy
      simp only [hx,hy,ite_true,weight_addRow,weight_transposed]
      have he : rowWeight w (Fin.cons c x) = w c * rowWeight w x := by
        simp [rowWeight,Fin.prod_univ_succ]
      rw [he]
      exact le_of_eq (by ring)
  · rw [ite_eq_right h]
    apply mul_nonneg (hw _).le
    apply mul_nonneg (weight_pos hw _).le
    apply mul_nonneg <;> exact ite_nonneg (rowWeight_pos hw _).le le_rfl

theorem strip_bound (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (E : Matrix (Fin (n+1)) (Fin (n+1)) ι → Prop)
    (P : Matrix (Fin n) (Fin n) ι → (Fin n → ι) → Prop)
    (D : Matrix (Fin (n+2)) (Fin n) ι → Prop)
    (hE : ∀ B x y (c : ι), E (addRow (Fin.cons c x) (addRow y Bᵀ)ᵀ) → P B x ∧ P Bᵀ y)
    (hD : ∀ B x y, P B x → P B y → D (addRow y (addRow x B))) :
    mass w E ≤ mass w D := by
  refine (two_strips hw hs E P hE).trans (le_trans ?_ (two_rows hw P D hD))
  have tr : (∑ B, weight w B * hit w (P B)^2) = ∑ B, weight w B * hit w (P Bᵀ)^2 := by
    rw [sum_transposed]
    simp only [weight_transposed]
  have h : ∑ B, weight w B * (hit w (P B) * hit w (P Bᵀ)) ≤
      ((∑ B, weight w B * hit w (P B)^2) + ∑ B, weight w B * hit w (P Bᵀ)^2) / 2 := by
    rw [← sum_add_distrib,Finset.sum_div]
    apply sum_le_sum
    intro B _
    rw [← mul_add,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (hit w (P B) - hit w (P Bᵀ))])
      (weight_pos hw _).le
  rw [← tr,add_self_div_two] at h
  exact h

end JSS.Proper.SquareProof
