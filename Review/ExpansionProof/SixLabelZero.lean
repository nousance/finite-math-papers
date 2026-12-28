module

public import Review.ExpansionProof.SixLabelCores
public import Review.ExpansionProof.SixLabelZeroCount

@[expose] public section

/-!
# One-zero gains of the four-dimensional families

The argument also applies when labels are copied. A forced zero requires
a sole opposite column. There are exactly twelve choices with the ignored
bit restored, and no other label admits a forced zero.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Core FourCube
open scoped Classical

variable {m : ℕ} {V : Space m}

theorem fourSpaces_forcedZero {i : Fin m} (hV : V ∈ fourSpaces m)
    (hi : (forcedZero V i).Nonempty) :
    (forcedZero V i).card = 12 ∧ ∀ j, j ≠ i → forcedZero V j = ∅ := by
  obtain ⟨A,rfl⟩ := exists_rows hV
  obtain ⟨b,hb,ht⟩ := good_iff.mpr hV
  have hs := soleOpposite_of_forcedZero hb ht hi
  refine ⟨soleOpposite_card hb hs, ?_⟩
  intro j hj
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  exact hj ((soleOpposite_of_forcedZero hb ht ⟨y,hy⟩).unique hs)

theorem fourSpaces_gain (hV : V ∈ fourSpaces m) : gain V = 0 ∨ gain V = 3/2 := by
  by_cases he : ∀ i ∈ active V, forcedZero V i = ∅
  · exact Or.inl (gain_eq_zero he)
  push Not at he
  obtain ⟨i,hi,hy⟩ := he
  obtain ⟨hc,hs⟩ := fourSpaces_forcedZero hV hy
  right
  rw [gain_eq_single hi (fun j _ => hs j), hc, (mem_fourSpaces.mp hV).2.2.2]
  norm_num

end FiniteMath.Boundary.Expansion.Sixth

namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Sixth Sixth.FourCube
open scoped Classical

variable {s r : ℕ} {V : Space s}

theorem cores_four_forcedZero (hV : V ∈ cores s r) (hd : finrank ℝ V = 4) (hs : 6 ≤ s) :
    ∀ i ∈ active V, forcedZero V i = ∅ := by
  have he := (mem_cores.mp hV).2.1
  rw [cores_four_eq (by omega), mem_filter] at hV
  obtain ⟨A,rfl⟩ := exists_rows hV.1
  have hg := good_iff.mpr hV.1
  have ha := (reduced_iff hg).mp hV.2
  obtain ⟨b,hb,ht⟩ := hg
  intro i _
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have := (soleOpposite_of_forcedZero hb ht ⟨y,hy⟩).size ha
  omega

theorem cores_four_gain (hV : V ∈ cores s r) (hd : finrank ℝ V = 4) (hs : 6 ≤ s) :
    gain V = 0 := gain_eq_zero (cores_four_forcedZero hV hd hs)

theorem cores_five_forcedZero {W : Space 5} (hW : W ∈ cores 5 1) :
    ∃ i ∈ active W, (forcedZero W i).card = 12 ∧
      ∀ j ∈ active W, j ≠ i → forcedZero W j = ∅ := by
  rw [cores_four_eq (s := 5) (r := 1) rfl, mem_filter] at hW
  obtain ⟨A,rfl⟩ := exists_rows hW.1
  have hg := good_iff.mpr hW.1
  have ha := (reduced_iff hg).mp hW.2
  obtain ⟨b,hb,ht⟩ := hg
  obtain ⟨i,hi⟩ := soleOpposite_five hb ht ha
  have hc := soleOpposite_card hb hi
  have hn := card_pos.mp (show 0 < (forcedZero (rowSpan A) i).card from by omega)
  exact ⟨i,hW.2.1 i,hc, fun j _ => (fourSpaces_forcedZero hW.1 hn).2 j⟩

theorem cores_five_gain {W : Space 5} (hW : W ∈ cores 5 1) : gain W = 3/2 := by
  obtain ⟨i,hi,hc,hs⟩ := cores_five_forcedZero hW
  rw [cores_four_eq (s := 5) (r := 1) rfl, mem_filter] at hW
  rw [gain_eq_single hi hs, hc, (mem_fourSpaces.mp hW.1).2.2.2]
  norm_num

end FiniteMath.Boundary.Expansion.Lift
end
