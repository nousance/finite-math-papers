module

public import Review.ExpansionProof.SixLabelException

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Attachments preserving the maximal four-dimensional one-zero gain

A basis contributes precisely when the exceptional projective column
occurs once. Removing its label leaves a surjection onto the complete
class. Each space is counted with the same basis multiplicity as before.
-/

theorem exceptional_gain {A : Rows m} {b : Bool} (h : ray A ∈ exceptional m b) :
    rowSpan A ∈ fourSpaces m ∧ gain (rowSpan A) = 3/2 := by
  obtain ⟨hb,i,hi⟩ := mem_exceptional.mp h
  change SoleOpposite A b i at hi
  have hg : Good (rays A) := by
    refine ⟨b,hb,(ray A i).2,?_⟩
    exact ray_eq hi.1 ▸ ray_mem A i
  have hV := good_iff.mp hg
  have hc := soleOpposite_card hb hi
  have hn := card_pos.mp (show 0 < (forcedZero (rowSpan A) i).card from by omega)
  have hs := (fourSpaces_forcedZero hV hn).2
  have hact : i ∈ active (rowSpan A) := by rw [active_rowSpan hg]; exact mem_univ _
  refine ⟨hV,?_⟩
  rw [gain_eq_single hact (fun j _ => hs j),hc,(mem_fourSpaces.mp hV).2.2.2]
  norm_num

theorem exceptional_iff {A : Rows m} :
    ray A ∈ exceptional m false ∪ exceptional m true ↔
      rowSpan A ∈ (fourSpaces m).filter (fun V => gain V = 3/2) := by
  rw [mem_union,mem_filter]
  constructor
  · exact fun h => h.elim exceptional_gain exceptional_gain
  · rintro ⟨hV,hg⟩
    have hn : ¬ ∀ i ∈ active (rowSpan A), forcedZero (rowSpan A) i = ∅ := by
      intro he
      rw [gain_eq_zero he] at hg
      norm_num at hg
    push Not at hn
    obtain ⟨i,-,hi⟩ := hn
    obtain ⟨b,hb,ht⟩ := good_iff.mpr hV
    have he : ray A ∈ exceptional m b :=
      mem_exceptional.mpr ⟨hb,i,soleOpposite_of_forcedZero hb ht hi⟩
    cases b
    · exact Or.inl he
    · exact Or.inr he

def exceptionalArrays (m : ℕ) : Finset (Rows m) :=
  (arrays m).filter (fun A => gain (rowSpan A) = 3/2)

theorem mem_exceptionalArrays {A : Rows m} :
    A ∈ exceptionalArrays m ↔ rowSpan A ∈ (fourSpaces m).filter (fun V => gain V = 3/2) := by
  rw [exceptionalArrays, mem_filter, mem_arrays, mem_filter]

theorem exceptionalArrays_card (m : ℕ) :
    (exceptionalArrays m).card =
      ((fourSpaces m).filter (fun V => gain V = 3/2)).card * 384 := by
  have ht : Set.MapsTo (rowSpan (m := m)) (↑(exceptionalArrays m))
      (↑((fourSpaces m).filter (fun V => gain V = 3/2))) := fun _ h => mem_exceptionalArrays.mp h
  have hf (V : Space m) (h : V ∈ (fourSpaces m).filter (fun V => gain V = 3/2)) :
      ((exceptionalArrays m).filter (fun A => rowSpan A = V)).card = 384 := by
    have he : (exceptionalArrays m).filter (fun A => rowSpan A = V) =
        (arrays m).filter (fun A => rowSpan A = V) := by
      ext A
      rw [mem_filter, mem_exceptionalArrays, mem_filter, mem_filter, mem_arrays]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun hA => ⟨⟨hA.1,hA.2.symm ▸ (mem_filter.mp h).2⟩,hA.2⟩⟩
    rw [he, array_fiber (mem_filter.mp h).1]
  rw [card_eq_sum_card_fiberwise ht, sum_congr rfl hf]
  simp

theorem count_gain_three_halves (m : ℕ) :
    ((fourSpaces (m+1)).filter (fun V => gain V = 3/2)).card * 384 =
      (2 * ((m+1) * (4 * hits m 4 4))) * 2 ^ (m+1) := by
  have he : ((exceptional (m+1) false ∪ exceptional (m+1) true) ×ˢ
      (univ : Finset (Fin (m+1) → Bool))).card = (exceptionalArrays (m+1)).card := by
    apply card_equiv (assemble (m+1))
    intro z
    rw [mem_product, mem_exceptionalArrays, ← exceptional_iff, ray_assemble]
    simp
  rw [card_product, card_union_of_disjoint (exceptional_disjoint _), exceptional_card,
    exceptional_card, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    exceptionalArrays_card, ← two_mul] at he
  exact he.symm

end FourCube

/-- Precisely 1920 active six-label spaces have one-zero gain 3/2. -/
theorem six_sharp_count :
    ((fourSpaces 6).filter (fun V => gain V = 3/2)).card = 1920 := by
  apply Nat.mul_right_cancel (show 0 < 384 by decide)
  rw [show 6 = 5 + 1 from rfl, FourCube.count_gain_three_halves]
  decide

end FiniteMath.Boundary.Expansion.Sixth
end
