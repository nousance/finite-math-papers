module

public import Review.ExpansionProof.GainCorrection
public import Review.ExpansionProof.Direction

@[expose] public section

/-! # Uniform multiplicity of the negative copy terms at fixed defect -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Core Finset
open Sixth.Triples
open scoped Classical

variable {m d : ℕ} {W : Space m} {e : ℝ}

/-- Singleton blocks give a factor one in the normalized ternary count.
Each active label contributes a factor at most three, before reversal. -/
theorem twice_multiplicity_le (hW : W ∈ copies m d) :
    2 * (r W + (extra W).card) ≤ 3^(active W).card := by
  obtain ⟨k, C, _, rfl⟩ := mem_copies.mp hW
  rw [r_copy, extra_copy, ← card_union_of_disjoint C.disjoint_incident_extra]
  have h := C.card_all_ternary
  have he : (∏ j ∈ nonsingletons C, (3^C.size j - 2^C.size j)) =
      ∏ j, (3^C.size j - 2^C.size j) := by
    refine prod_subset (subset_univ _) fun j _ hj => ?_
    norm_num [size_of_singleton C j hj]
  rw [← he] at h
  rw [card_active, ← prod_pow_eq_pow_sum]
  refine (le_add_of_nonneg_right (Nat.zero_le _)).trans (h.trans_le ?_)
  exact prod_le_prod fun _ _ => Nat.sub_le _ _

theorem multiplicity_le (hW : W ∈ copies m d) :
    r W + (extra W).card ≤ 3^(2*d+2) := by
  have h := (twice_multiplicity_le hW).trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) (copies_support hW).2)
  omega

theorem coefficient_le (hW : W ∈ copies m d) (he : e = 0 ∨ e = 1) :
    |e - (r W : ℝ) - ((extra W).card : ℝ)| ≤ 1 + (3:ℝ)^(2*d+2) := by
  have h : (r W : ℝ) + (extra W).card ≤ (3:ℝ)^(2*d+2) := by
    exact_mod_cast multiplicity_le hW
  have hn := Nat.cast_nonneg (α := ℝ) (r W)
  have hp := Nat.cast_nonneg (α := ℝ) (extra W).card
  rw [abs_le]
  rcases he with rfl | rfl <;> constructor <;> linarith

end FiniteMath.Boundary.Expansion.Correction
end
