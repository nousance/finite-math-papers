module

public import Review.ExpansionProof.PartitionPairs

@[expose] public section

/-!
# Ternary weights and enumeration of signed copy systems

Each free block receives one ternary letter. The fixed orientations determine
all remaining letters without changing which of the two signs has weight p.
The finite list of systems is checked against the count of all presentations.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Small

open Finset Core Expansion Expansion.Sixth.Triples
open scoped Classical

variable {m k : ℕ}

/-- Reverse the two signs at a negatively oriented label. Zero is unchanged. -/
def orientLetter (o : Bool) (a : Fin 3) : Fin 3 :=
  if o then a else ![0, 2, 1] a

def duplicateWord (C : SignedCopy m k) (y : Word k) : Word m :=
  fun i => orientLetter (C.orient i) (y (C.block i))

theorem duplicateWord_rep (C : SignedCopy m k) (y : Word k) (j : Fin k) :
    duplicateWord C y (C.rep j) = y j := by
  simp [duplicateWord, orientLetter, C.block_rep, C.orient_rep]

theorem wordVec_duplicateWord (C : SignedCopy m k) (y : Word k) :
    wordVec (duplicateWord C y) = C.lift (wordVec y) := by
  funext i
  simp only [wordVec, vector, duplicateWord, SignedCopy.lift_apply]
  generalize y (C.block i) = a
  cases C.orient i <;> fin_cases a <;>
    norm_num [letter, orientLetter, sign, FiniteMath.Review.ExpansionGeometry.sign]

private theorem wordVec_injective : Function.Injective (wordVec (m := m)) := by
  intro x y h
  funext i
  have he : (letter (x i) : ℝ) = (letter (y i) : ℝ) := congrFun h i
  generalize x i = a at he ⊢
  generalize y i = b at he ⊢
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [letter] at he

theorem actual_copy (r p b : ℝ) (C : SignedCopy m k) :
    actual r p b C.space = ∑ y : Word k, colMass r p b (duplicateWord C y) := by
  rw [actual, ← sum_filter]
  symm
  refine sum_bij (fun y _ => duplicateWord C y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y _
    exact mem_filter.mpr ⟨mem_univ _, wordVec y, (wordVec_duplicateWord C y).symm⟩
  · intro x _ y _ he
    funext j
    simpa only [duplicateWord_rep] using congrFun he (C.rep j)
  · intro x hx
    refine ⟨x ∘ C.rep, mem_univ _, wordVec_injective ?_⟩
    rw [wordVec_duplicateWord]
    exact funext fun i => (C.mem_iff.mp (mem_filter.mp hx).2 i).symm

/-- A list of systems with pairwise distinct spaces is exhaustive once it
meets the presentation count. The test for distinctness uses just the
block and sign of each representative. -/
theorem sum_copies {ι : Type} [Fintype ι] (C : ι → SignedCopy m k)
    (hd : k + 2 = m)
    (ha : ∀ u j, 2 ≤ (univ.filter fun i => (C u).block i = j).card)
    (hsep : ∀ u v,
      (∀ i, (C u).block i = (C u).block ((C v).rep ((C v).block i))) →
      (∀ i, (C u).orient i = ((C v).orient i == (C u).orient ((C v).rep ((C v).block i)))) →
      u = v)
    (hcard : (Partition.fullFamily m 2).card = Fintype.card ι)
    (f : Space m → ℝ) :
    (∑ V ∈ Partition.fullFamily m 2, f V) = ∑ u, f (C u).space := by
  have hi : Function.Injective (fun u => (C u).space) := by
    intro u v huv
    have hp : ((C u).block, (C u).orient) ∈ presentations m k :=
      mem_presentations.mpr (ha u)
    obtain ⟨hb, ho⟩ := (allowed_eq_iff hp (C v)).mp huv
    exact hsep u v hb ho
  have he : univ.image (fun u => (C u).space) = Partition.fullFamily m 2 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro V hV
      obtain ⟨u, _, rfl⟩ := mem_image.mp hV
      refine mem_filter.mpr ⟨Partition.mem_family.mpr ⟨k, C u, hd, rfl⟩, (full_iff _).mpr ?_⟩
      intro j
      rw [size_eq]
      exact ha u j
    · rw [card_image_of_injective _ hi, card_univ, hcard]
  rw [← he, sum_image hi.injOn]

end FiniteMath.Boundary.Links.Small
end
