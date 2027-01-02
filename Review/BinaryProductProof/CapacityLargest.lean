module

public import Review.BinaryProductProof.CapacityCount

@[expose] public section

/-! # The largest capacity -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {r a : ℕ}

/-- The last coefficient. -/
theorem A_last (hr : 2 ≤ r) (ha : 1 ≤ a) :
    A r a (r-2) = 2^(r-1) * r.choose 2 * (2^(r-2)).choose (a-1) := by
  have pos : 0 < 2^(r-2) := by positivity
  obtain ⟨a, rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
  have p := Nat.choose_succ_succ (2^(r-2)) a
  rw [A, Nat.sub_self, sum_range_one]
  simp only [Nat.add_zero]
  rw [Nat.div_self pos, Nat.choose_self, Nat.choose_self, p, show r-2+1 = r-1 by omega, Nat.add_sub_cancel]
  push_cast
  ring

/-- Every occurring capacity is available at a spanning set. -/
theorem exists_available (hr : 2 ≤ r) (ha : 1 ≤ a) {b q : ℕ} (h : J (r-1) a b q ≠ 0) :
    ∃ P ∈ spanSets r a, q = r + #(extra P) := by
  by_cases hb : 1 ≤ b
  · have e := bases (r := r) (a := a) (b := b) (q := q) (by omega) ha hb
    have nz : ∑ P ∈ (half r).powersetCard a with Spans P ∧ (tests P).ncard = q,
        (number b (tests P) : ℚ) / number r (tests P) ≠ 0 := by
      intro z
      rw [z, mul_zero] at e
      exact h (by exact_mod_cast e)
    obtain ⟨P, hP, -⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨hP, sp, card⟩ := mem_filter.mp hP
    exact ⟨P, mem_filter.mpr ⟨hP, sp⟩, by rw [← card, tests_ncard (mem_powersetCard.mp hP).1 sp]⟩
  · exfalso
    apply h
    obtain rfl : b = 0 := by omega
    unfold J
    refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.mpr fun M hM => ?_)).trans
      (Set.ncard_empty _)
    have := hM.2.1
    have le := M.rank_le_width
    omega

theorem capacity_bound (hr : 7 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) {b q : ℕ} (h : J (r-1) a b q ≠ 0) :
    q ≤ 2*r-2 := by
  have pos : 0 < 2^(r-1) := by positivity
  obtain ⟨P, hP, rfl⟩ := exists_available (by omega) (by omega) h
  by_cases many : 5 ≤ #(extra P)
  · obtain ⟨i, j, s, K, h⟩ := star_extra (by omega) ha hP many
    have := h.card_le
    rw [← h.card_eq] at this
    omega
  · omega

theorem sizes (hr : 7 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) :
    (∃ b, J (r-1) a b (2*r-2) ≠ 0) ↔ a ≤ 2^(r-2) + 1 := by
  have pos : 0 < 2^(r-1) := by positivity
  have last := A_last (r := r) (a := a) (by omega) (by omega)
  have two : 0 < r.choose 2 := Nat.choose_pos (by omega)
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨P, hP, e⟩ := exists_available (by omega) (by omega) h
    by_contra no
    have count := exact_extra (r := r) (a := a) (t := r-2) (by omega) ha (by omega)
    rw [last, Nat.choose_eq_zero_of_lt (show 2^(r-2) < a-1 by omega), Nat.cast_zero, mul_zero] at count
    have zero : #{P ∈ spanSets r a | #(extra P) = r-2} = 0 := by exact_mod_cast count
    have mem : P ∈ {P ∈ spanSets r a | #(extra P) = r-2} := mem_filter.mpr ⟨hP, by omega⟩
    rw [card_eq_zero.mp zero] at mem
    exact notMem_empty _ mem
  · intro le
    refine ⟨r, fun z => ?_⟩
    have f := formula_five (r := r) (a := a) (t := r-2) (u := 0) (by omega) ha (by omega) (by omega)
    rw [Nat.add_zero, show r+(r-2) = 2*r-2 by omega, z, last] at f
    have c : 0 < (2^(r-2)).choose (a-1) := Nat.choose_pos (by omega)
    have c' : (0 : ℚ) < (2^(r-2)).choose (a-1) := by exact_mod_cast c
    have two' : (0 : ℚ) < r.choose 2 := by exact_mod_cast two
    have : (0 : ℚ) < 2^(r-1) * r.choose 2 * (2^(r-2)).choose (a-1) *
        ((r-2).choose 0 / (((0 : ℕ)+1) * 2^0)) := by
      rw [Nat.choose_zero_right]; positivity
    rw [← f] at this
    simp at this

theorem largest (hr : 7 ≤ r) :
    IsGreatest {q | ∃ a b, 15*2^(r-1) ≤ 32*a ∧ J (r-1) a b q ≠ 0} (2*r-2) := by
  have p : 2^(r-1) = 2 * 2^(r-2) := by rw [← pow_succ']; congr 1; omega
  constructor
  · have ha : 15*2^(r-1) ≤ 32*(2^(r-2)+1) := by omega
    obtain ⟨b, h⟩ := (sizes hr ha).mpr le_rfl
    exact ⟨_, b, ha, h⟩
  · rintro q ⟨a, b, ha, h⟩
    exact capacity_bound hr ha h

theorem rank_seven : (∀ a b, J 6 a b 12 ≠ 0 → a ≤ 33) ∧
    ∀ a, 30 ≤ a → ((∃ b, J 6 a b 12 ≠ 0) ↔ a = 30 ∨ a = 31 ∨ a = 32 ∨ a = 33) := by
  have key : ∀ a, 30 ≤ a → ((∃ b, J 6 a b 12 ≠ 0) ↔ a ≤ 33) := fun a ha =>
    sizes (r := 7) le_rfl (by norm_num; omega)
  refine ⟨fun a b h => ?_, fun a ha => (key a ha).trans (by omega)⟩
  by_cases ha : 30 ≤ a
  · exact (key a ha).mp ⟨b, h⟩
  · omega

end SignProjection.Spanning
