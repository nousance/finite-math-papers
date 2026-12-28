module

public import Review.CubeSectionProof.CutCoverage
public import Review.CubeSectionProof.SeparatedDigits

@[expose] public section
/-!
# Labelling every assignment by a binary integer

Small prescribed costs in singleton neighbourhoods make the labels visible
modulo 2^d. Distinct placements will recover the labels even after sorting.
-/
noncomputable section
namespace CubeSections.Cuts
open Finset CliqueCounts
open scoped Classical

variable {V : Type} [Fintype V]

def index (x : V) : ℕ := (Fintype.equivFin V x).val

lemma index_inj : Function.Injective (index (V := V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

def tag (S : Finset V) := binarySum (S.image index)

lemma tag_lt (S : Finset V) : tag S < 2^Fintype.card V := by
  apply Digits.bounded
  intro i hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Fintype.equivFin V x).isLt

lemma tag_inj : Function.Injective (tag (V := V)) :=
  fun _ _ h => image_injective index_inj (Digits.unique h)

@[simp] lemma tag_empty : tag (∅ : Finset V) = 0 := by simp [tag,binarySum]

lemma tag_cost (V : Type) [Fintype V] : Cost (2^Fintype.card V) (tag (V := V)) := by
  have h (x : V) :
      Cost (2^index x) (fun S : Finset V => if x ∈ S then 2^index x else 0) := by
    simpa using (Cost.root {x}).scale (2^index x)
  have sum' (S : Finset V) : (∑ x, if x ∈ S then 2^index x else 0) = tag S := by
    rw [tag,binarySum,sum_image index_inj.injOn,← sum_filter]
    congr 1
    ext
    simp
  have cost := Cost.sum univ (fun x : V => 2^index x)
    (fun x (S : Finset V) => if x ∈ S then 2^index x else 0) (fun x _ => h x)
  have lt : (∑ x : V, 2^index x) < 2^Fintype.card V := by
    simpa [tag,binarySum,sum_image index_inj.injOn] using tag_lt (univ : Finset V)
  simpa only [sum'] using cost.pad lt.le

end CubeSections.Cuts
