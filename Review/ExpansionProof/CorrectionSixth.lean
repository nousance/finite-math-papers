module

public import Review.ExpansionProof.CorrectionFair
public import Review.ExpansionProof.Sixth

@[expose] public section

/-! # The general correction at d = 2, j = 0

The ternary calculation at the fair law recovers the six-term sign
calculation, including the lower-order coefficients on both events.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Finset
open scoped Classical

theorem cutoff_two : cutoff 2 = 1/8 := by norm_num [cutoff]

theorem strict_two (m : ℕ) :
    strict m 2 = (Sixth.planes m 2).filter (fun V => fair V ≠ 1/8) := by
  ext V
  rw [mem_strict, mem_filter, Sixth.mem_planes, Sixth.closed_sign, cutoff_two]
  exact ⟨fun ⟨hs, hd, hf⟩ => ⟨⟨hs, hd, hf.le⟩, hf.ne'⟩,
    fun ⟨⟨hs, hd, hf⟩, hn⟩ => ⟨hs, hd, hf.lt_of_ne hn.symm⟩⟩

theorem spanned_two (m : ℕ) :
    spanned m 2 = (Sixth.planes m 2).filter (fun V => fair V = 1/8) := by
  ext V
  rw [mem_spanned, mem_filter, Sixth.mem_planes, Sixth.closed_sign, cutoff_two]
  exact ⟨fun ⟨hs, hd, hf⟩ => ⟨⟨hs, hd, hf.ge⟩, hf⟩,
    fun ⟨⟨hs, hd, _⟩, he⟩ => ⟨hs, hd, he⟩⟩

theorem copies_two (m : ℕ) : copies m 2 = Sixth.planes m 3 := by
  ext V
  rw [mem_copies, Sixth.mem_three_iff]

theorem strictTerms_two (n : ℕ) :
    strictTerms 2 0 n n 0 0 = Sixth.fiveTerms n := by
  rw [strictTerms, strict_two, sum_filter]
  simp only [power_fair]
  rw [Sixth.counts.two_sum n (fun p => if p ≠ 1/8 then p ^ n else 0)]
  norm_num [c, Sixth.fiveTerms]
  ring

theorem spanned_two_card (n : ℕ) :
    ((spanned n 2).card : ℝ) =
      3840 * (n.choose 6 : ℝ) + 3360 * n.choose 7 + 26880 * n.choose 8 := by
  have h := Sixth.counts.two_sum n (fun p => if p = 1/8 then 1 else 0)
  rw [← sum_filter, ← spanned_two, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  norm_num
  ring

theorem incidence_two (n : ℕ) (e : ℝ) :
    e * Partition.A 3 n - Partition.I 2 n =
      8 * (n.choose 4 : ℝ) * (e-7) + 80 * n.choose 5 * (e-10) +
        120 * n.choose 6 * (e-13) := by
  have h := Sixth.triple_sum n (fun t => e - t)
  rw [← copies_two] at h
  have he (W) (hW : W ∈ copies n 2) : Sixth.predCount W = r W := by
    obtain ⟨k, C, hd, rfl⟩ := mem_copies.mp hW
    rw [Sixth.predCount_copy C hd, r_copy]
  rw [sum_sub_distrib, sum_congr (f := fun W => (Sixth.predCount W : ℝ))
    (g := fun W => (r W : ℝ)) rfl (fun W hW => by rw [he W hW]), sum_const,
    nsmul_eq_mul, Partition.card_copies, ← Nat.cast_sum, Partition.sum_r, mul_comm] at h
  norm_num at h
  exact h

theorem coeff_two (n : ℕ) (e : ℝ) :
    coeff (spanned n 2).card 2 0 n e = Sixth.sixthCoeff n e := by
  norm_num [coeff, c, spanned_two_card, Sixth.sixthCoeff]
  linarith [incidence_two n e]

theorem correction_two (n : ℕ) (e : ℝ) :
    strictTerms 2 0 n n 0 0 + correction 2 0 n n 0 0 e = Sixth.sixTerms n e := by
  rw [strictTerms_two, correction_fair (Nat.add_zero n), coeff_two, cutoff_two,
    Sixth.sixTerms, mul_comm]

end FiniteMath.Boundary.Expansion.Correction
end
