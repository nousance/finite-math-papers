module

public import Review.ExpansionProof.LinkRankDefs

@[expose] public section

/-!
# The canonical signed partition of an array

The column span detects exactly which rows coincide up to sign.
A sign column fixes the orientation of each row relative to its least
representative. Thus a positive-rank array with no repeated types
can be duplicated and then decoded without any choice of signs.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Expansion
open scoped Classical Matrix

variable {m n d a : ℕ}

theorem types_full_iff {A : Board m n} :
    types A = m ↔ Lift.NoCopies (Submodule.span ℝ (Set.range A.col)) := by
  let V := Submodule.span ℝ (Set.range A.col)
  have h : types A = m ↔ Set.InjOn (Lift.classRep V) (↑(univ : Finset (Fin m))) := by
    rw [← card_image_iff, card_fin]
    rfl
  rw [h]
  exact ⟨fun hi i j he => hi (mem_univ i) (mem_univ j) ((Lift.copy_iff_rep V i j).mp he),
    fun hn i _ j _ he => hn i j ((Lift.copy_iff_rep V i j).mpr he)⟩

/-- Transposition exchanges the two type counts and preserves rank. -/
theorem sector_transpose (m n d a b : ℕ) :
    sector m n d a b = sector n m d b a := by
  unfold sector
  rw [← count_transpose d (fun A : Board n m => types A = b ∧ types Aᵀ = a)]
  congr 1
  funext A
  exact propext and_comm

namespace Compression

def cols (x : SignArray m n) : Core.Space m :=
  Submodule.span ℝ (Set.range (signMatrix x).col)

theorem cols_expand (C : Core.SignedCopy m a) (x : SignArray a n) :
    cols (Copy.expand C x) = Lift.liftSpace C (cols x) := by
  rw [cols, Lift.liftSpace, cols, Submodule.map_span, ← Set.range_comp]
  have he : (signMatrix (Copy.expand C x)).col = C.lift ∘ (signMatrix x).col := by
    funext j
    exact C.signs_duplicate (fun i => x i j)
  rw [he]

theorem cols_reps (C : Core.SignedCopy m a) (x : SignArray m n) :
    cols (Copy.reps C x) = Lift.forget C (cols x) := by
  rw [cols, Lift.forget, cols, Submodule.map_span, ← Set.range_comp]
  rfl

/-- Expansion preserves the opposite type count even at rank zero. -/
theorem opposite (C : Core.SignedCopy m a) (x : SignArray a n) :
    types (signMatrix (Copy.expand C x))ᵀ = types (signMatrix x)ᵀ :=
  congrArg Lift.numClasses (Copy.row_span C x)

theorem accepted_nonempty {x : SignArray a n} (hd : 0 < d)
    (hr : (signMatrix x).rank = d) : (Core.accepted (cols x)).Nonempty := by
  have hn := hd.trans_le (hr.ge.trans (signMatrix x).rank_le_width)
  let j : Fin n := ⟨0, hn⟩
  exact ⟨fun i => x i j, Core.mem_accepted.mpr (Submodule.subset_span ⟨j, rfl⟩)⟩

/-- The type count is the number of blocks, and the least-representative
signing recovers the given signed partition. -/
theorem decode (q : Lift.Signing m a) {x : SignArray a n}
    (hd : 0 < d) (hr : (signMatrix x).rank = d) (ht : types (signMatrix x) = a) :
    ∃ h : Lift.numClasses (cols (Copy.expand (Lift.system q) x)) = a,
      Lift.signing (cols (Copy.expand (Lift.system q) x)) h = q := by
  rw [cols_expand]
  have hnc : Lift.NoCopies (cols x) := types_full_iff.mp ht
  exact ⟨Lift.numClasses_lift q (cols x) hnc,
    Lift.signing_lift q (cols x) hnc (accepted_nonempty hd hr) _⟩

/-- For arbitrary arrays the canonical representatives have distinct
types and re-expansion recovers the array entry by entry. -/
theorem encode (y : SignArray m n) (ht : types (signMatrix y) = a) :
    ∃ q : Lift.Signing m a, ∃ x : SignArray a n,
      types (signMatrix x) = a ∧ Copy.expand (Lift.system q) x = y := by
  let q := Lift.signing (cols y) (show Lift.numClasses (cols y) = a from ht)
  let C := Lift.system q
  refine ⟨q, Copy.reps C y, types_full_iff.mpr ?_, Copy.expand_reps C y ?_⟩
  · change Lift.NoCopies (cols (Copy.reps C y))
    rw [cols_reps]
    exact Lift.noCopies_forget (cols y) ht
  · exact fits_iff_le.mpr (Lift.le_system (cols y) ht)

end Compression
end FiniteMath.Boundary.Links.Fiber
end
