module

public import Review.ExpansionProof.GainSupport
public import Review.ExpansionProof.CorrectionSum

@[expose] public section

/-! # Gains and active supports of the two copy terms in Corollary 13 -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Core Finset
open scoped Classical

variable {m d : ℕ} {V W : Space m}

theorem copies_gain (hW : W ∈ copies m d) : gain W = 0 := by
  obtain ⟨k, C, _, rfl⟩ := mem_copies.mp hW
  exact C.copy_gain

theorem copies_support (hW : W ∈ copies m d) :
    d+2 ≤ (active W).card ∧ (active W).card ≤ 2*d+2 := by
  obtain ⟨k, C, hd, rfl⟩ := mem_copies.mp hW
  exact C.copy_support hd

theorem extra_active (hW : W ∈ copies m d) (hV : V ∈ extra W) :
    active V = active W := by
  obtain ⟨k, C, _, rfl⟩ := mem_copies.mp hW
  rw [extra_copy] at hV
  exact C.extra_active hV

theorem extra_support (hW : W ∈ copies m d) (hV : V ∈ extra W) :
    d+2 ≤ (active V).card ∧ (active V).card ≤ 2*d+2 := by
  rw [extra_active hW hV]
  exact copies_support hW

theorem extra_sigma (hW : W ∈ copies m d) (hV : V ∈ extra W) :
    sigma V = sigma W := by
  have h := accepted_signSpan V
  rw [extra_span hW hV] at h
  rw [sigma, sigma, extra_active hW hV, h]

theorem extra_gain_cases (hW : W ∈ copies m d) (hV : V ∈ extra W) :
    gain V = 2 ∨ gain V ≤ 1 := by
  obtain ⟨k, C, _, rfl⟩ := mem_copies.mp hW
  rw [extra_copy] at hV
  exact C.extra_gain_cases hV

theorem extra_gain_defect_one (hW : W ∈ copies m 1) (hV : V ∈ extra W) : gain V = 2 := by
  obtain ⟨k, C, hd, rfl⟩ := mem_copies.mp hW
  rw [extra_copy] at hV
  exact C.extra_gain_defect_one hd hV

theorem extra_unmarked (hd : 1 ≤ d) (hW : W ∈ copies m d) (hV : V ∈ extra W)
    (hne : gain V ≠ 2) : 2 ≤ d ∧ gain V ≤ 1 := by
  refine ⟨?_, (extra_gain_cases hW hV).resolve_left hne⟩
  by_contra hn
  have : d = 1 := by omega
  subst d
  exact hne (extra_gain_defect_one hW hV)

end FiniteMath.Boundary.Expansion.Correction
end
