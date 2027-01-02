module

public import Review.ExpansionProof.LinkFiberDefs

@[expose] public section

/-!
# Removing the prescribed signed copies at a fixed rank

A sign array fitting a signed partition is determined by the rows at the
representatives of its blocks. Duplicating those rows with their prescribed
orientations leaves the entire row span unchanged. Counts therefore agree
even after imposing an arbitrary event on the opposite span.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Expansion
open scoped Classical Matrix

variable {m n d k : ℕ}

theorem fits_iff_le {V : Core.Space m} {A : Board m n} :
    fits V A ↔ Submodule.span ℝ (Set.range A.col) ≤ V := by
  rw [Submodule.span_le]
  constructor
  · rintro h _ ⟨j, rfl⟩
    exact h j
  · intro h j
    exact h (Set.mem_range_self j)

namespace Copy

variable (C : Core.SignedCopy m d)

def expand (x : SignArray d n) : SignArray m n :=
  fun i j => C.duplicate (fun r => x r j) i

def reps (y : SignArray m n) : SignArray d n := y ∘ C.rep

@[simp] theorem at_rep (x : SignArray d n) (i : Fin d) (j : Fin n) :
    expand C x (C.rep i) j = x i j := by
  simp [expand, Core.SignedCopy.duplicate, C.orient_rep, C.block_rep]

@[simp] theorem reps_expand (x : SignArray d n) : reps C (expand C x) = x := by
  funext i j
  exact at_rep C x i j

theorem fits_expand (x : SignArray d n) : fits C.space (signMatrix (expand C x)) := by
  intro j
  exact ⟨Core.signs (fun i => x i j), (C.signs_duplicate _).symm⟩

theorem expand_reps (y : SignArray m n) (hy : fits C.space (signMatrix y)) :
    expand C (reps C y) = y := by
  funext i j
  apply FiniteMath.Review.ExpansionGeometry.sign_injective
  refine (congrFun (C.signs_duplicate (fun r => y (C.rep r) j)) i).trans ?_
  exact ((C.mem_iff.mp (hy j)) i).symm

theorem row_span (x : SignArray d n) :
    Submodule.span ℝ (Set.range (signMatrix (expand C x))ᵀ.col) =
      Submodule.span ℝ (Set.range (signMatrix x)ᵀ.col) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have he : (signMatrix (expand C x))ᵀ.col i =
        Core.sign (C.orient i) • (signMatrix x)ᵀ.col (C.block i) := by
      funext j
      exact congrFun (C.signs_duplicate (fun r => x r j)) i
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨C.rep i, ?_⟩
    funext j
    exact congrArg Core.sign (at_rep C x i j)

theorem rank (x : SignArray d n) : (signMatrix (expand C x)).rank = (signMatrix x).rank := by
  have h := congrArg (fun V : Core.Space n => Module.finrank ℝ V) (row_span C x)
  simpa only [Matrix.finrank_span_range_col, Matrix.rank_transpose] using h

end Copy

/-- The bijection preserves every rank, including ranks below the number
of block representatives. -/
theorem strip_at (d r : ℕ) {m n k : ℕ} {V : Core.Space m} (hv : V ∈ Partition.family m k)
    (hd : d + k = m) (P : Core.Space n → Prop) :
    count m n r (fun A => fits V A ∧ P (Submodule.span ℝ (Set.range Aᵀ.col))) =
      count d n r (fun A => P (Submodule.span ℝ (Set.range Aᵀ.col))) := by
  obtain ⟨e, C, he, rfl⟩ := Partition.mem_family.mp hv
  have : e = d := by omega
  subst e
  unfold count
  symm
  refine card_bij (fun x _ => Copy.expand C x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, Copy.rank, Copy.fits_expand, Copy.row_span] at hx ⊢
    exact hx
  · intro x _ y _ h
    simpa only [Copy.reps_expand] using congrArg (Copy.reps C) h
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨hr, hv, hp⟩ := hy
    have h := Copy.expand_reps C y hv
    refine ⟨Copy.reps C y, ?_, h⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← Copy.rank C, ← Copy.row_span C, h]
    exact ⟨hr, hp⟩

theorem strip (d : ℕ) {m n k : ℕ} {V : Core.Space m} (hv : V ∈ Partition.family m k)
    (hd : d + k = m) (P : Core.Space n → Prop) :
    count m n d (fun A => fits V A ∧ P (Submodule.span ℝ (Set.range Aᵀ.col))) =
      count d n d (fun A => P (Submodule.span ℝ (Set.range Aᵀ.col))) :=
  strip_at d d hv hd P

/-- Equivalently, one may test all occurrences on the opposite side. -/
theorem strip_fits (d : ℕ) {m n k : ℕ} {V : Core.Space m} (hv : V ∈ Partition.family m k)
    (hd : d + k = m) (E : (Core.Space n → Prop) → Prop) :
    count m n d (fun A => fits V A ∧ E (fun U => fits U Aᵀ)) =
      count d n d (fun A => E (fun U => fits U Aᵀ)) := by
  simpa only [fits_iff_le] using strip d hv hd (fun W => E (fun U => W ≤ U))

end FiniteMath.Boundary.Links.Fiber
end
