module

public import Review.ExpansionProof.SixLabelDistinct
public import Review.ExpansionProof.LiftDefs

@[expose] public section

/-!
# The four-dimensional rows of the reduced core table

The projective column criterion gives the counts in Proposition 12 at
all defects with four free inputs. Specializing to defect two also
separates the copy and copy-free contributions on six fixed labels.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Sixth Sixth.FourCube
open scoped Classical

theorem cores_four_eq {s r : ℕ} (h : s = 4 + r) :
    cores s r = (fourSpaces s).filter Reduced := by
  ext V
  rw [mem_cores, mem_filter, mem_fourSpaces]
  constructor
  · rintro ⟨hr,hd,hs,ha⟩
    have hf : finrank ℝ V = 4 := by omega
    rw [hf] at ha
    exact ⟨⟨hf,eq_univ_of_forall hr.1,hs,by omega⟩,hr⟩
  · rintro ⟨⟨hd,-,hs,ha⟩,hr⟩
    exact ⟨hr,by omega,hs,by rw [ha,hd]; decide⟩

/-- All reduced cores with four free inputs, including the exclusion
of every larger defect. -/
theorem card_cores_four (s r : ℕ) (h : s = 4 + r) :
    (cores s r).card =
      if r = 1 then 80 else if r = 2 then 1440 else if r = 3 then 13440
        else if r = 4 then 26880 else 0 := by
  rw [cores_four_eq h]
  subst s
  by_cases hr : r ≤ 4
  · apply Nat.mul_right_cancel (show 0 < 384 by decide)
    rw [reduced_count]
    interval_cases r <;> decide
  · have he : ((fourSpaces (4+r)).filter Reduced).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro V hV
      have := reduced_size hV
      omega
    rw [he]
    split_ifs <;> omega

end FiniteMath.Boundary.Expansion.Lift

namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Core Lift
open scoped Classical

theorem six_reduced_count : ((fourSpaces 6).filter Reduced).card = 1440 := by
  rw [← cores_four_eq (s := 6) (r := 2) rfl]
  exact card_cores_four 6 2 rfl

theorem six_copy_count :
    ((fourSpaces 6).filter (fun V => ∃ i j, i ≠ j ∧ CopyAt V i j)).card = 2400 := by
  have he : (fourSpaces 6).filter (fun V => ∃ i j, i ≠ j ∧ CopyAt V i j) =
      (fourSpaces 6).filter (fun V => ¬ Reduced V) := by
    ext V
    rw [mem_filter, mem_filter]
    refine and_congr_right fun hV => ?_
    have ha : ∀ i, i ∈ active V := by rw [(mem_fourSpaces.mp hV).2.1]; simp
    rw [Reduced, and_iff_right ha]
    push Not
    simp only [and_comm]
  rw [he]
  have h := card_filter_add_card_filter_not (s := fourSpaces 6) Reduced
  rw [six_reduced_count, six_space_count] at h
  omega

end FiniteMath.Boundary.Expansion.Sixth
end
