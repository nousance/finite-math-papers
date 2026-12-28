module

public import Review.ExpansionProof.LeadersPlace
public import Review.ExpansionProof.SixLabelSharp

@[expose] public section

/-!
# The positive-gain six-label sharpness term

For defect two, the surviving sign words of a six-label space at the
cutoff form four independent antipodal pairs. Apply the signed basis
count with a unique exceptional column.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Leaders

open Module Finset Core Correction Sixth
open scoped Classical

theorem sharp_six :
    sharp 6 = (fourSpaces 6).filter (fun V => gain V = 3/2) := by
  ext V
  rw [sharp_full, mem_spanned_half, mem_filter, mem_fourSpaces]
  constructor
  · rintro ⟨⟨hs, hd, hc⟩, ha, hg⟩
    have he : finrank ℝ V = 4 := by omega
    rw [he] at hc
    exact ⟨⟨he, ha, hs, by omega⟩, hg⟩
  · rintro ⟨⟨hd, ha, hs, hc⟩, hg⟩
    exact ⟨⟨hs, by omega, by rw [hd, hc]; decide⟩, ha, hg⟩

theorem sharp_count : (sharp 6).card = 1920 := by rw [sharp_six, six_sharp_count]

theorem sharp_coeff : ((sharp 6).card : ℝ) / (6 : ℕ).factorial = 8/3 := by
  rw [sharp_count]
  norm_num [Nat.factorial]

theorem sharp_card (m : ℕ) : (sharp m).card = m.choose 6 * 1920 := by
  rw [sharp_choose, sharp_count]

theorem sharp_pos {m : ℕ} (hm : 6 ≤ m) : 0 < (sharp m).card := by
  rw [sharp_card]
  exact Nat.mul_pos (Nat.choose_pos hm) (by decide)

end FiniteMath.Boundary.Expansion.Leaders
end
