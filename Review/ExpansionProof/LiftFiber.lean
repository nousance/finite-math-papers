module

public import Review.ExpansionProof.Lift

@[expose] public section

/-! # The fiber over a prescribed set of active representatives -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Place
open scoped Classical

variable {k r s : ℕ} {A : Finset (Fin k)} (h : A.card = s)

theorem fiber_iff (U : Space k) :
    U ∈ (distinct k r).filter (fun X => active X = A) ↔
      shrink h U ∈ cores s r ∧ inflate h (shrink h U) = U := by
  rw [mem_filter, mem_cores_iff, ← distinct_inflate h, ← active_inflate h]
  constructor
  · rintro ⟨hu, ha⟩
    rw [inflate_shrink h U ha.le]
    exact ⟨⟨hu, ha⟩, rfl⟩
  · rintro ⟨⟨hu, ha⟩, he⟩
    rw [he] at hu ha
    exact ⟨hu, ha⟩

def fiberEquiv (r : ℕ) (h : A.card = s) :
    ↥((distinct k r).filter (fun U => active U = A)) ≃ ↥(cores s r) where
  toFun U := ⟨shrink h U.val, ((fiber_iff h U.val).mp U.property).1⟩
  invFun T := ⟨inflate h T.val, (fiber_iff h _).mpr (by
    rw [shrink_inflate]; exact ⟨T.property, rfl⟩)⟩
  left_inv U := Subtype.ext ((fiber_iff h U.val).mp U.property).2
  right_inv T := Subtype.ext (shrink_inflate h T.val)

include h in
theorem card_distinct_fiber :
    ((distinct k r).filter (fun U => active U = A)).card = (cores s r).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (fiberEquiv r h)

theorem liftSpace_top {m : ℕ} (C : SignedCopy m k) : liftSpace C ⊤ = C.space :=
  Submodule.map_top _

theorem card_active_space {m : ℕ} (C : SignedCopy m k) :
    (active C.space).card = m - k + (copied C).card := by
  have ht : active (⊤ : Space k) = ∅ := by ext; simp
  rw [← liftSpace_top C, card_active_liftSpace, ht, empty_union]

end FiniteMath.Boundary.Expansion.Lift
end
