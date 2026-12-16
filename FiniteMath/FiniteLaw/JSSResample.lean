module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Resampling a rectangle of a product-weighted array

Exchanging a rectangle with an independent copy preserves joint product
weight. This gives a finite-sum conditional estimate for any fixed choice
of the rectangle, even when its translated event depends on exposed cells.
-/

noncomputable section
open Finset Matrix
open scoped Classical

namespace JSS.Sparse

variable {I J M N ι : Type}
variable {w : ι → ℝ}

section Weights

variable [Fintype I] [Fintype J]

def weight (w : ι → ℝ) (X : Matrix I J ι) : ℝ := ∏ i, ∏ j, w (X i j)

lemma weight_pos (hpos : ∀ x, 0 < w x) (X : Matrix I J ι) : 0 < weight w X :=
  prod_pos fun _ _ => prod_pos fun _ _ => hpos _

variable [DecidableEq I] [DecidableEq J]

def mass [Fintype ι] (w : ι → ℝ) (E : Matrix I J ι → Prop) : ℝ :=
  ∑ X, if E X then weight w X else 0

lemma weight_sum [Fintype ι] (hsum : ∑ x, w x = 1) :
    (∑ X : Matrix I J ι, weight w X) = 1 := by
  have row : (∑ x : J → ι, ∏ j, w (x j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : J) (x : ι) => w x)]
    simp [hsum]
  rw [← Equiv.sum_comp Matrix.of]
  change (∑ X : I → J → ι, ∏ i, ∏ j, w (X i j)) = 1
  rw [← Fintype.prod_sum (fun (_ : I) (x : J → ι) => ∏ j, w (x j))]
  simp [row]

lemma mass_univ [Fintype ι] (hsum : ∑ x, w x = 1) :
    mass w (fun _ : Matrix I J ι => True) = 1 := by
  simpa [mass] using (weight_sum (I := I) (J := J) hsum)

lemma mass_mono [Fintype ι] (hpos : ∀ x, 0 < w x) {E F : Matrix I J ι → Prop}
    (h : ∀ X, E X → F X) : mass w E ≤ mass w F := by
  unfold mass
  refine sum_le_sum fun X _ => ?_
  by_cases hE : E X
  · simp only [hE, h X hE, ite_true, le_rfl]
  · simp only [hE, ite_false]
    split
    · exact (weight_pos hpos X).le
    · exact le_rfl

end Weights

section Replacement

variable (e : M ↪ I) (f : N ↪ J)

def embedCell (u : M × N) : I × J := (e u.1, f u.2)

lemma embedCell_inj : Function.Injective (embedCell e f) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change (e i, f j) = (e k, f l) at h
  exact Prod.ext (e.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

def replace (X : Matrix I J ι) (Y : Matrix M N ι) : Matrix I J ι :=
  Matrix.of fun i j => Function.extend (embedCell e f)
    (fun x => Y x.1 x.2) (fun x => X x.1 x.2) (i,j)

@[simp] lemma replace_in (X : Matrix I J ι) (Y : Matrix M N ι) (i : M) (j : N) :
    replace e f X Y (e i) (f j) = Y i j :=
  (embedCell_inj e f).extend_apply (fun x => Y x.1 x.2) (fun x => X x.1 x.2) (i,j)

lemma replace_out (X : Matrix I J ι) (Y : Matrix M N ι) {i : I} {j : J}
    (h : (i,j) ∉ Set.range (embedCell e f)) : replace e f X Y i j = X i j :=
  Function.extend_apply' (f := embedCell e f) (fun x => Y x.1 x.2) (fun x => X x.1 x.2) (i,j) h

@[simp] lemma replace_sub (X : Matrix I J ι) (Y : Matrix M N ι) :
    (replace e f X Y).submatrix e f = Y := by
  ext
  exact replace_in e f X Y _ _

lemma replace_restore (X : Matrix I J ι) (Y : Matrix M N ι) :
    replace e f (replace e f X Y) (X.submatrix e f) = X := by
  ext i j
  by_cases h : (i,j) ∈ Set.range (embedCell e f)
  · obtain ⟨⟨k,l⟩, hkl⟩ := h
    change (e k, f l) = (i,j) at hkl
    cases hkl
    exact replace_in e f _ _ _ _
  · rw [replace_out _ _ _ _ h, replace_out _ _ _ _ h]

def exchange : Equiv.Perm (Matrix I J ι × Matrix M N ι) :=
  Function.Involutive.toPerm (fun p => (replace e f p.1 p.2, p.1.submatrix e f)) (by
    rintro ⟨X,Y⟩
    exact Prod.ext (replace_restore e f X Y) (replace_sub e f X Y))

variable [Fintype I] [Fintype J] [Fintype M] [Fintype N]

lemma weight_exchange (hpos : ∀ x, 0 < w x) (X : Matrix I J ι) (Y : Matrix M N ι) :
    weight w (replace e f X Y) * weight w (X.submatrix e f) = weight w X * weight w Y := by
  have h := Fintype.prod_of_injective (embedCell e f) (embedCell_inj e f)
    (fun z => w (Y z.1 z.2) / w (X (e z.1) (f z.2)))
    (fun z => w (replace e f X Y z.1 z.2) / w (X z.1 z.2))
    (by
      rintro ⟨i,j⟩ hz
      dsimp only
      rw [replace_out _ _ _ _ hz, div_self (hpos _).ne'])
    (by
      intro z
      simp only [embedCell, replace_in])
  simp only [Fintype.prod_prod_type, prod_div_distrib] at h
  have eq : weight w (replace e f X Y) / weight w X =
      weight w Y / weight w (X.submatrix e f) := h.symm
  exact ((div_eq_div_iff (weight_pos hpos X).ne' (weight_pos hpos _).ne').mp eq).trans
    (mul_comm _ _)

variable [Fintype ι] [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

/-- Conditioning on everything outside the rectangle, expressed as a finite sum. -/
lemma mass_rect (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (E : Matrix I J ι → Prop) (B : Matrix I J ι → Matrix M N ι → Prop)
    (hE : ∀ X Y, E (replace e f X Y) ↔ E X)
    (hB : ∀ X Y Z, B (replace e f X Y) Z ↔ B X Z) :
    mass w (fun X => E X ∧ B X (X.submatrix e f)) =
      ∑ X, if E X then weight w X * mass w (B X) else 0 := by
  calc
    _ = ∑ p : Matrix I J ι × Matrix M N ι,
        if E p.1 ∧ B p.1 (p.1.submatrix e f) then
          weight w p.1 * weight w p.2 else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun X _ => ?_
      by_cases hx : E X ∧ B X (X.submatrix e f)
      · simp only [hx, true_and, ite_true, ← mul_sum, weight_sum hsum, mul_one]
      · simp only [hx, ite_false, sum_const_zero]
    _ = ∑ p : Matrix I J ι × Matrix M N ι,
        if E p.1 ∧ B p.1 p.2 then weight w p.1 * weight w p.2 else 0 := by
      apply Fintype.sum_equiv (exchange e f)
      rintro ⟨X,Y⟩
      change (if E X ∧ B X (X.submatrix e f) then weight w X * weight w Y else 0) =
        if E (replace e f X Y) ∧ B (replace e f X Y) (X.submatrix e f) then
          weight w (replace e f X Y) * weight w (X.submatrix e f) else 0
      simp only [hE, hB, weight_exchange e f hpos]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun X _ => ?_
      by_cases hx : E X
      · simp only [hx, true_and, ite_true, mass, mul_sum, mul_ite, mul_zero]
      · simp only [hx, false_and, ite_false, sum_const_zero]

lemma mass_rect_le (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (E : Matrix I J ι → Prop) (B : Matrix I J ι → Matrix M N ι → Prop)
    (hE : ∀ X Y, E (replace e f X Y) ↔ E X)
    (hB : ∀ X Y Z, B (replace e f X Y) Z ↔ B X Z)
    {b : ℝ} (hb : ∀ X, mass w (B X) ≤ b) :
    mass w (fun X => E X ∧ B X (X.submatrix e f)) ≤ mass w E * b := by
  rw [mass_rect e f hpos hsum E B hE hB, mass, sum_mul]
  refine sum_le_sum fun X _ => ?_
  by_cases hx : E X
  · simp only [hx, ite_true]
    exact mul_le_mul_of_nonneg_left (hb X) (weight_pos hpos X).le
  · simp [hx]

lemma mass_submatrix (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (B : Matrix M N ι → Prop) :
    mass w (fun X : Matrix I J ι => B (X.submatrix e f)) = mass w B := by
  have h := mass_rect e f hpos hsum (fun _ => True) (fun _ => B)
    (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  simpa only [true_and, ite_true, ← sum_mul, weight_sum hsum, one_mul] using h

end Replacement

section Union

variable [Fintype I] [Fintype J] [Fintype ι] [DecidableEq I] [DecidableEq J]

lemma mass_union_le {K : Type} [Fintype K] (hpos : ∀ x, 0 < w x)
    (E : Matrix I J ι → Prop) (B : K → Matrix I J ι → Prop)
    (hc : ∀ X, E X → ∃ k, B k X)
    {b : ℝ} (hb : ∀ k, mass w (B k) ≤ b) :
    mass w E ≤ Fintype.card K * b := by
  calc
    _ ≤ ∑ k, mass w (B k) := by
      unfold mass
      rw [sum_comm]
      refine sum_le_sum fun X _ => ?_
      have hn (k : K) (_ : k ∈ univ) : 0 ≤ if B k X then weight w X else 0 :=
        ite_nonneg (weight_pos hpos X).le le_rfl
      split
      next h =>
        obtain ⟨k,hk⟩ := hc X h
        simpa only [hk, ite_true] using single_le_sum hn (mem_univ k)
      next => exact sum_nonneg hn
    _ ≤ ∑ _ : K, b := sum_le_sum fun k _ => hb k
    _ = _ := by simp

lemma mass_or_le (hpos : ∀ x, 0 < w x) (E F : Matrix I J ι → Prop) :
    mass w (fun X => E X ∨ F X) ≤ mass w E + mass w F := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  by_cases h : E X <;> by_cases g : F X <;> simp [h, g, (weight_pos hpos X).le]

lemma mass_transpose (E : Matrix J I ι → Prop) :
    mass w (fun X : Matrix I J ι => E Xᵀ) = mass w E := by
  let e : Matrix I J ι ≃ Matrix J I ι := ⟨Matrix.transpose, Matrix.transpose,
    Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  apply Fintype.sum_equiv e
  intro X
  have h : weight w X = weight w Xᵀ := prod_comm
  simp only [h, e, Equiv.coe_fn_mk]

end Union

end JSS.Sparse
