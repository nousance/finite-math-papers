module

public import Review.ExpansionProof.LocalDefs

@[expose] public section

/-!
# Rank tails under restriction of an iid array

Any fixed injective selection of rows and columns has the smaller product
law. Transfer an event through this selection whenever its implication holds
pointwise, then use monotonicity of real rank for submatrices.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

/-- Restrict a larger sample to the selected entries. -/
theorem prob_restrict {m k n l : ℕ} {r p q : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1)
    {s : Fin k → Fin m} {u : Fin l → Fin n}
    (hs : Function.Injective s) (hu : Function.Injective u)
    {E : Sample m n → Prop} {F : Sample k l → Prop}
    (h : ∀ x, E x → F (subSample s u x)) :
    prob r p q E ≤ prob r p q F :=
  (prob_mono hr hp hq h).trans_eq (prob_subSample hsum hs hu F)

/-- If every completion preserves the event on the selected entries, the
larger event has at least the probability of the smaller one. -/
theorem prob_extend {m k n l : ℕ} {r p q : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1)
    {s : Fin k → Fin m} {u : Fin l → Fin n}
    (hs : Function.Injective s) (hu : Function.Injective u)
    {E : Sample m n → Prop} {F : Sample k l → Prop}
    (h : ∀ x, F (subSample s u x) → E x) :
    prob r p q F ≤ prob r p q E :=
  (prob_subSample hsum hs hu F).symm.trans_le (prob_mono hr hp hq h)

open Finset Module in
/-- Restoring the omitted rows can raise rank by at most their number. -/
theorem rank_pad_rows {m k n : ℕ} {s : Fin k → Fin m} (hs : Function.Injective s)
    (x : Sample m n) :
    (realMat x).rank ≤ (realMat (subSample s id x)).rank + (m-k) := by
  let I := (univ.image s)ᶜ
  let A := realMat (subSample s id x)
  let B := (realMat x).submatrix (fun i : ↥I => i.val) id
  have hB : B.rank ≤ m-k := by
    refine B.rank_le_card_height.trans_eq ?_
    simp only [I, Fintype.card_coe, card_compl, card_image_of_injective _ hs,
      card_univ, Fintype.card_fin]
  let U := Submodule.span ℝ (Set.range A.row)
  let V := Submodule.span ℝ (Set.range B.row)
  have hle : Submodule.span ℝ (Set.range (realMat x).row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ univ.image s
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (le_sup_left : U ≤ U ⊔ V) (Submodule.subset_span ⟨j, rfl⟩)
    · exact (le_sup_right : V ≤ U ⊔ V)
        (Submodule.subset_span ⟨⟨i, mem_compl.mpr hi⟩, rfl⟩)
  have hr := Submodule.finrank_mono hle
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hu : finrank ℝ U = A.rank := Matrix.finrank_span_range_row A
  have hv : finrank ℝ V = B.rank := Matrix.finrank_span_range_row B
  rw [Matrix.finrank_span_range_row] at hr
  change (realMat x).rank ≤ A.rank + (m-k)
  omega

theorem trim_rows {m k n t : ℕ} {r p q : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1) (hk : k ≤ m) :
    prob r p q (fun x : Sample m n => (realMat x).rank ≤ t) ≤
      prob r p q (fun y : Sample k n => (realMat y).rank ≤ t) :=
  prob_restrict hr hp hq hsum (Fin.castLE_injective hk) Function.injective_id
    fun x hx => (Matrix.rank_submatrix_le (realMat x) (Fin.castLE hk) id).trans hx

theorem trim_point {m k n t : ℕ} {r p q : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1) (hk : k ≤ m) :
    prob r p q (fun x : Sample m n => (realMat x).rank = t) ≤
      prob r p q (fun y : Sample k n => (realMat y).rank ≤ t) :=
  (prob_mono hr hp hq fun _ hx => hx.le).trans (trim_rows hr hp hq hsum hk)

theorem trim_columns {m k n t : ℕ} {r p q : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1) (hk : k ≤ n) :
    prob r p q (fun x : Sample m n => (realMat x).rank ≤ t) ≤
      prob r p q (fun y : Sample m k => (realMat y).rank ≤ t) :=
  prob_restrict hr hp hq hsum Function.injective_id (Fin.castLE_injective hk)
    fun x hx => (Matrix.rank_submatrix_le (realMat x) id (Fin.castLE hk)).trans hx

end FiniteMath.Boundary.OneSide
end
