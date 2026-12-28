module

public import Review.ExpansionProof.LeadersPairs
public import Review.ExpansionProof.LeadersSharp
public import Review.ExpansionProof.LiftGainExtrema
public import Review.ExpansionProof.HexadCount
public import Review.ExpansionProof.SixLabelCores
public import Review.ExpansionProof.ProfileDefs

@[expose] public section

/-!
# Fixed-label coefficients of the leading sign-spanned families

For L the core uses eight labels and the copy defect is d − 2.
For U these numbers are five and d − 1. Both cores contribute two
thirds of the factorial of their size. The remaining disjoint signed
pairs give precisely the two factorial denominators in (18.1).
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Leaders

open Finset Core Lift
open scoped Classical

variable {m d : ℕ} {V : Space m}

theorem gain_large (hv : V ∈ large m d) : gain V = 0 :=
  gain_top (mem_large.mp hv).1 (mem_large.mp hv).2

theorem two_le_of_large (hv : V ∈ large m d) : 2 ≤ d := by
  obtain ⟨hsp, ha⟩ := mem_large.mp hv
  rw [← coreDefect_top hsp ha]
  exact coreDefect_le hsp

theorem large_empty (m : ℕ) (hd : d < 2) : large m d = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hv => hd.not_ge (two_le_of_large hv)

theorem large_count (hd : 2 ≤ d) :
    (large (2*d+4) d).card =
      (2*d+4).choose (2*(d-2)) * Partition.aCoeff (d-2) (2*(d-2)) * 26880 := by
  have he : d+6+d = 2*d+4+2 := by omega
  rw [← card_cores_eight]
  apply card_of_lifts _ he (by omega) (by omega)
  · intro V hv
    obtain ⟨hsp, ha⟩ := mem_large.mp hv
    exact ⟨hsp, coreDefect_top hsp ha⟩
  · intro q U hu
    have hsp := (spanned_liftSpace he (system q) U).mpr (mem_distinct.mp hu).1
    rw [large_full, and_iff_right hsp]
    exact top_iff q U he hu rfl

theorem middle_count (hd : 1 ≤ d) :
    (middle (2*d+3) d).card =
      (2*d+3).choose (2*(d-1)) * Partition.aCoeff (d-1) (2*(d-1)) * 80 := by
  have he : d+4+d = 2*d+3+1 := by omega
  have hcore : (cores 5 1).card = 80 := card_cores_four 5 1 rfl
  rw [← hcore]
  apply card_of_lifts _ he (by omega) (by omega)
  · intro V hv
    obtain ⟨hsp, ha, hg⟩ := mem_middle.mp hv
    exact ⟨hsp, coreDefect_next hsp ha hg⟩
  · intro q U hu
    have hsp := (spanned_liftSpace he (system q) U).mpr (mem_distinct.mp hu).1
    rw [middle_full, and_iff_right hsp]
    exact next_iff q U he hu rfl

theorem large_coeff (d : ℕ) :
    ((large (2*d+4) d).card : ℝ) / (2*d+4).factorial = Profile.L d := by
  rw [Profile.L]
  split
  · rename_i hd
    exact normalize (s := 8) (by omega) (by decide) (large_count hd)
  · rename_i hd
    rw [large_empty _ (lt_of_not_ge hd), card_empty, Nat.cast_zero, zero_div]

theorem middle_coeff (hd : 1 ≤ d) :
    ((middle (2*d+3) d).card : ℝ) / (2*d+3).factorial = Profile.U d :=
  normalize (s := 5) (by omega) (by decide) (middle_count hd)

theorem large_full_pos (hd : 2 ≤ d) : 0 < (large (2*d+4) d).card := by
  have h := Profile.L_pos hd
  rw [← large_coeff, lt_div_iff₀ (by positivity), zero_mul] at h
  exact_mod_cast h

theorem middle_full_pos (hd : 1 ≤ d) : 0 < (middle (2*d+3) d).card := by
  have h := Profile.U_pos d
  rw [← middle_coeff hd, lt_div_iff₀ (by positivity), zero_mul] at h
  exact_mod_cast h

theorem large_lower (m : ℕ) (hd : 2 ≤ d) : m.choose (2*d+4) ≤ (large m d).card := by
  rw [large_choose]
  exact Nat.le_mul_of_pos_right _ (large_full_pos hd)

theorem middle_lower (m : ℕ) (hd : 1 ≤ d) : m.choose (2*d+3) ≤ (middle m d).card := by
  rw [middle_choose]
  exact Nat.le_mul_of_pos_right _ (middle_full_pos hd)

theorem large_pos (hd : 2 ≤ d) (hm : 2*d+4 ≤ m) : 0 < (large m d).card :=
  (Nat.choose_pos hm).trans_le (large_lower m hd)

theorem middle_pos (hd : 1 ≤ d) (hm : 2*d+3 ≤ m) : 0 < (middle m d).card :=
  (Nat.choose_pos hm).trans_le (middle_lower m hd)

end FiniteMath.Boundary.Expansion.Leaders
end
