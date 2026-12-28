module

public import Review.ExpansionProof.LocalDefs

@[expose] public section

/-!
# Folding bounded defects after duplicating rows and columns

Both projections are surjections onto the original labels. Folding a chosen
set of rows takes its image under the first projection. This loses at most
as many labels as were added. The folded submatrix is obtained by choosing
one representative per row and column, so its rank can only decrease.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Finset Function
open scoped Classical

variable {m l u v t a b s L : ℕ} {r : Fin m → Fin u} {c : Fin l → Fin v}

/-- Even for a set meeting only some of the copies, the total number of
added labels bounds the drop in cardinality. -/
theorem fold_card (hr : Surjective r) (I : Finset (Fin m)) :
    I.card + u ≤ (I.image r).card + m := by
  have h : (I.image r)ᶜ ⊆ Iᶜ.image r := by
    intro i hi
    obtain ⟨j, rfl⟩ := hr i
    exact mem_image.mpr ⟨j, mem_compl.mpr (fun hj =>
      mem_compl.mp hi (mem_image_of_mem r hj)), rfl⟩
  have h₀ := (card_le_card h).trans card_image_le
  have h₁ := card_compl_add_card I
  have h₂ := card_compl_add_card (I.image r)
  rw [Fintype.card_fin] at h₁ h₂
  omega

/-- Recover original columns and keep one row from each nonempty fiber. -/
theorem fold_rank (hc : Surjective c) (x : Sample u v) (I : Finset (Fin m)) :
    ((realMat x).submatrix (fun i : ↥(I.image r) => i.val) id).rank ≤
      ((realMat (subSample r c x)).submatrix (fun i : ↥I => i.val) id).rank := by
  have hreps (i : ↥(I.image r)) : ∃ j : ↥I, r j.val = i.val := by
    obtain ⟨j, hj, he⟩ := mem_image.mp i.property
    exact ⟨⟨j, hj⟩, he⟩
  choose f hf using hreps
  obtain ⟨g, hg⟩ := hc.hasRightInverse
  let A := (realMat (subSample r c x)).submatrix (fun i : ↥I => i.val) id
  have hA : (realMat x).submatrix (fun i : ↥(I.image r) => i.val) id =
      A.submatrix f g := by
    ext i j
    change (realMat x) i.val j = (realMat x) (r (f i).val) (c (g j))
    rw [hf, hg j]
  rw [hA]
  exact A.rank_submatrix_le f g

/-- An added row can account for at most one unit of row defect. -/
theorem fold_rowLocal (hr : Surjective r) (hc : Surjective c)
    (hm : m < u + a) (hs : a * s ≤ L) {x : Sample u v}
    (h : rowLocal a s (subSample r c x)) : rowLocal 1 L x := by
  obtain ⟨I, hI, hd⟩ := h
  refine ⟨I.image r, by simpa using card_image_le.trans (hI.trans hs), ?_⟩
  have h₀ := fold_card hr I
  have h₁ := fold_rank (r := r) hc x I
  omega

/-- Copy the indicated label into each of the new positions. -/
def projection (a : ℕ) (i : Fin u) : Fin (u+a) → Fin u :=
  Fin.append id (fun _ => i)

@[simp] theorem projection_old (a : ℕ) (i k : Fin u) :
    projection a i (Fin.castAdd a k) = k := Fin.append_left _ _ _

@[simp] theorem projection_new (i : Fin u) (k : Fin a) :
    projection a i (Fin.natAdd u k) = i := Fin.append_right _ _ _

theorem projection_surjective (a : ℕ) (i : Fin u) : Surjective (projection a i) :=
  fun k => ⟨Fin.castAdd a k, projection_old a i k⟩

/-- Add a copies of row i and b copies of column j. In the new corner
all entries are the old intersection. -/
def duplicate (a b : ℕ) (i : Fin u) (j : Fin v) (x : Sample u v) : Sample (u+a) (v+b) :=
  subSample (projection a i) (projection b j) x

theorem recover (a b : ℕ) (i : Fin u) (j : Fin v) (x : Sample u v) :
    subSample (Fin.castAdd a) (Fin.castAdd b) (duplicate a b i j x) = x := by
  funext k h
  simp [subSample, duplicate]

/-- Even the choices of row and column may depend on the input. -/
theorem duplicate_injective (a b : ℕ) (i : Sample u v → Fin u) (j : Sample u v → Fin v) :
    Injective (fun x => duplicate a b (i x) (j x) x) := by
  intro x y he
  exact (recover a b (i x) (j x) x).symm.trans
    ((congrArg (subSample (Fin.castAdd a) (Fin.castAdd b)) he).trans
      (recover a b (i y) (j y) y))

theorem duplicate_rank (a b : ℕ) (i : Fin u) (j : Fin v) (x : Sample u v) :
    (realMat (duplicate a b i j x)).rank = (realMat x).rank := by
  refine le_antisymm ((realMat x).rank_submatrix_le (projection a i) (projection b j)) ?_
  have h :
      (realMat (subSample (Fin.castAdd a) (Fin.castAdd b) (duplicate a b i j x))).rank ≤
      (realMat (duplicate a b i j x)).rank :=
    Matrix.rank_submatrix_le (realMat (duplicate a b i j x)) (Fin.castAdd a) (Fin.castAdd b)
  rwa [recover] at h

theorem duplicate_unlocalized (i : Fin u) (j : Fin v)
    (ha : (a+1) * s ≤ L) (hb : (b+1) * s ≤ L)
    {x : Sample u v} (hx : unbordered t L x) :
    unlocalized t (a+1) (b+1) s (duplicate a b i j x) := by
  have hi := projection_surjective a i
  have hj := projection_surjective b j
  refine ⟨(duplicate_rank _ _ _ _ _).trans_le hx.1, ?_, ?_⟩
  · exact fun h => hx.2.1 (fold_rowLocal hi hj (by omega) ha h)
  · exact fun h => hx.2.2 (fold_rowLocal (x := transpose x) hj hi (by omega) hb h)

end FiniteMath.Boundary.Converse
end
