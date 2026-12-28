module

public import Review.ExpansionProof.ExpansionWeights

@[expose] public section

/-! # Incidence weights on lower ideals -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

variable {D D' : Bool} {B C : ℝ} {m n k k' : ℕ}

/-- An order embedding whose image contains all predecessors of its
members preserves the recursively defined weights. -/
theorem w_of_lower_ideal (f : Witness D B m k → Witness D' C n k')
    (hinj : Function.Injective f) (hord : ∀ i j, f i < f j ↔ i < j)
    (hpred : ∀ j u, u < f j → ∃ i, f i = u) (j : Witness D B m k) :
    w (f j) = w j := by
  suffices w ∘ f = w from congrFun this j
  apply w_unique
  intro v
  rw [Function.comp_apply, w_rec]
  congr 1
  symm
  refine sum_bij (fun i _ => f i) ?_ (fun _ _ _ _ he => hinj he) ?_ (fun _ _ => rfl)
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (hord i v).mpr (mem_predecessors.mp hi)⟩
  · intro u hu
    obtain ⟨i, rfl⟩ := hpred v u (mem_filter.mp hu).2
    exact ⟨i, mem_predecessors.mpr ((hord i v).mp (mem_filter.mp hu).2), rfl⟩

theorem fair_mono {U V : Core.Space m} (h : U ≤ V) : fair U ≤ fair V := by
  unfold fair
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (Core.accepted_mono h)))
    (by positivity)

/-- Regard a retained space at the higher cutoff as a member of the larger
list at the lower cutoff. -/
def lowerCutoff (h : B ≤ C) (i : Witness D C m k) : Witness D B m k :=
  OrderDual.toDual ⟨space i, (space_listed i).1, (space_listed i).2.1,
    h.trans (space_listed i).2.2⟩

theorem lowerCutoff_injective (h : B ≤ C) :
    Function.Injective (lowerCutoff (D := D) (m := m) (k := k) h) :=
  fun _ _ he => space_injective (congrArg (space (B := B)) he)

theorem lowerCutoff_image (h : B ≤ C) (i : Witness D B m k) :
    (∃ j : Witness D C m k, lowerCutoff h j = i) ↔ C ≤ fair (space i) := by
  constructor
  · rintro ⟨j, rfl⟩
    exact (space_listed j).2.2
  · intro hf
    exact ⟨OrderDual.toDual ⟨space i, (space_listed i).1, (space_listed i).2.1, hf⟩, rfl⟩

theorem w_lowerCutoff (h : B ≤ C) (i : Witness D C m k) :
    w (lowerCutoff h i) = w i := by
  refine w_of_lower_ideal _ (lowerCutoff_injective h) (fun _ _ => Iff.rfl) ?_ i
  intro j u hu
  exact (lowerCutoff_image h u).mpr
    ((space_listed j).2.2.trans (fair_mono (witness_le_iff.mp hu.le)))

theorem Z_at_cutoff (h : B ≤ C) (D : Bool) (m k l : ℕ) (r p b : ℝ) :
    Z D C m k l r p b =
      ∑ i : Witness D B m k, if C ≤ fair (space i) then w i * actual r p b (space i)^l else 0 := by
  rw [Z, ← sum_filter]
  refine sum_bij (fun i _ => lowerCutoff h i) ?_
    (fun _ _ _ _ he => lowerCutoff_injective h he) ?_ ?_
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _, (space_listed i).2.2⟩
  · intro i hi
    obtain ⟨j, he⟩ := (lowerCutoff_image h i).mpr (mem_filter.mp hi).2
    exact ⟨j, mem_univ _, he⟩
  · intro i _
    rw [w_lowerCutoff]
    rfl

end FiniteMath.Boundary.Expansion
end
