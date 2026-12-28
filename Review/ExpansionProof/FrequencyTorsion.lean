module

public import Review.ExpansionUpper.Solution

@[expose] public section

/-! # The two exceptional frequency classes in a conditional sign law -/

noncomputable section
namespace FiniteMath.Boundary.Frequency

open Finset
open scoped Classical

variable {q : ℕ} [NeZero q]

private theorem phase_two_root {h : ZMod q} (h2 : 2 * h = 0) :
    ZMod.stdAddChar h = 1 ∨ ZMod.stdAddChar h = -1 := by
  rw [← sq_eq_one_iff, sq, ← AddChar.map_add_eq_mul, ← two_mul, h2, AddChar.map_zero_eq_one]

private theorem char_neg_one {h : ZMod q} (hn : h ≠ 0) (h2 : 2 * h = 0) :
    ZMod.stdAddChar h = -1 := by
  refine (phase_two_root h2).resolve_left fun he => hn ?_
  apply ZMod.injective_stdAddChar
  rwa [AddChar.map_zero_eq_one]

omit [NeZero q] in
private theorem zero_of_odd (ho : ¬Even q) {h : ZMod q} (h2 : 2 * h = 0) : h = 0 := by
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp ho
  have hq : (2 * (k : ZMod q) + 1) * h = 0 := by
    rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add, ← hk,
      ZMod.natCast_self, zero_mul]
  rw [add_mul, one_mul, mul_comm (2 : ZMod q), mul_assoc, h2, mul_zero, zero_add] at hq
  exact hq

omit [NeZero q] in
/-- The contributions from order four are absent for odd moduli. -/
theorem even_of_quarter {h : ZMod q} (h2 : 2 * h ≠ 0) (h4 : 4 * h = 0) : Even q := by
  by_contra ho
  exact h2 (zero_of_odd ho (by rw [← mul_assoc, show (2 : ZMod q) * 2 = 4 by ring, h4]))

/-- On an odd coordinate the two signs have opposite phases at a frequency of order four. -/
theorem quarter_phase {h : ZMod q} (h2 : 2 * h ≠ 0) (h4 : 4 * h = 0)
    {z : ℤ} (hz : Odd z) :
    ZMod.stdAddChar (-(h * (z : ZMod q))) = -ZMod.stdAddChar (h * (z : ZMod q)) := by
  have hh : 2 * (2 * h) = 0 := by linear_combination h4
  have hdouble : 2 * (h * (z : ZMod q)) = 2 * h := by
    obtain ⟨k, rfl⟩ := hz
    push_cast
    linear_combination (k : ZMod q) * h4
  let x := h * (z : ZMod q)
  have he : ZMod.stdAddChar (2 * x) * ZMod.stdAddChar (-x) = ZMod.stdAddChar x := by
    rw [← AddChar.map_add_eq_mul, show 2 * x + -x = x by ring]
  rw [hdouble, char_neg_one h2 hh, neg_one_mul] at he
  simpa using congrArg Neg.neg he

private def halves (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun h => 2 * h = 0

private def quarters (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun h => 2 * h ≠ 0 ∧ 4 * h = 0

private theorem halves_card_le :
    ((halves q).card : ℝ) ≤ if Even q then 2 else 1 := by
  split
  · have hcard : (halves q).card ≤ 2 := by
      refine le_trans (card_le_card_of_injOn (t := {(1 : ℂ), -1})
        ZMod.stdAddChar ?_ ZMod.injective_stdAddChar.injOn) card_le_two
      intro h hh
      simpa only [SetLike.mem_coe, Finset.mem_coe, mem_insert, mem_singleton] using
        phase_two_root (mem_filter.mp hh).2
    exact_mod_cast hcard
  · rename_i ho
    have hcard : (halves q).card ≤ 1 := by
      refine card_le_one.mpr fun h hh k hk => ?_
      rw [zero_of_odd ho (mem_filter.mp hh).2, zero_of_odd ho (mem_filter.mp hk).2]
    exact_mod_cast hcard

private theorem quarters_card_le : (quarters q).card ≤ (halves q).card := by
  by_cases hne : (quarters q).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have he {h : ZMod q} (hh : h ∈ quarters q) : ZMod.stdAddChar (2 * h) = -1 := by
      obtain ⟨hn, h4⟩ := (mem_filter.mp hh).2
      exact char_neg_one hn (by linear_combination h4)
    refine card_le_card_of_injOn (fun h => h - x) ?_ (fun _ _ _ _ => sub_left_inj.mp)
    intro h hh
    have heq : 2 * h = 2 * x := ZMod.injective_stdAddChar ((he hh).trans (he hx).symm)
    exact mem_filter.mpr ⟨mem_univ _, by rw [mul_sub, heq, sub_self]⟩
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Sum a uniform upper bound over each exceptional frequency class and the
Gaussian remainder. The order-two kernel costs one factor of two only for
even moduli. -/
theorem sum_le {f : ZMod q → ℝ} {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hm : ∀ h, f h ≤ 1)
    (hq : ∀ h, 2 * h ≠ 0 → 4 * h = 0 → f h ≤ D)
    (hr : ∀ h, 4 * h ≠ 0 → f h ≤ E) :
    ∑ h, f h ≤ (if Even q then 2 else 1 : ℝ) * (1 + D) + q * E := by
  calc
    _ ≤ ∑ h : ZMod q, ((if h ∈ halves q then (1 : ℝ) else 0) +
        (if h ∈ quarters q then D else 0) + E) := by
      refine sum_le_sum fun h _ => ?_
      by_cases h2 : 2 * h = 0
      · simp [halves, quarters, h2]
        exact (hm h).trans (le_add_of_nonneg_right hE)
      by_cases h4 : 4 * h = 0
      · simp [halves, quarters, h2, h4]
        exact (hq h h2 h4).trans (le_add_of_nonneg_right hE)
      simpa [halves, quarters, h2, h4] using hr h h4
    _ = ((halves q).card : ℝ) + ((quarters q).card : ℝ) * D + q * E := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
      simp [ZMod.card]
    _ ≤ _ := by
      have hq' : ((quarters q).card : ℝ) ≤ (if Even q then 2 else 1 : ℝ) :=
        (Nat.cast_le.mpr quarters_card_le).trans halves_card_le
      rw [mul_add, mul_one]
      exact add_le_add_left (add_le_add halves_card_le (mul_le_mul_of_nonneg_right hq' hD)) _

end FiniteMath.Boundary.Frequency
end
