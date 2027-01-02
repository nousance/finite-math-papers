module

public import Review.BinaryProductProof.CapacityPolynomial
public import Review.BinaryProductProof.CapacityStars

@[expose] public section

/-! # Spanning sets with exactly `t ≥ 5` extra forms -/

noncomputable section
namespace SignProjection.Spanning

open Finset Polynomial
open scoped Classical Nat

variable {r a t n : ℕ}

def A (r a t : ℕ) : ℚ :=
  2^(t+1) * r.choose 2 * (r-2).choose t * ∑ j ∈ range (r-2-t+1), (-2)^j * (r-2-t).choose j *
    (((2^(r-2) + 2^(r-2)/2^(t+j)).choose a : ℚ) - (2^(r-2)).choose a)

/-- The spanning sets of `a` points. -/
def spanSets (r a : ℕ) : Finset (Finset (Space r)) := (half r).powersetCard a |>.filter Spans

theorem star_extra {P : Finset (Space r)} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hP : P ∈ spanSets r a)
    (many : 5 ≤ #(extra P)) : ∃ i j s K, Star (extra P) i j s K := by
  obtain ⟨hP, sp⟩ := mem_filter.mp hP
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
  exact star_of_many (by omega) sub sp many (card ▸ ha)

theorem star_size (hr : 2 ≤ r) {F : Finset (Space r)} (hF : F ∈ stars r n) :
    #(domain F) = 2^(r-2) + 2^(r-2)/2^n := by
  obtain ⟨card, i, j, s, K, h⟩ := mem_stars.mp hF
  have e := h.domain_card
  have le := h.card_le
  rw [← h.card_eq] at le
  rw [card] at e le
  have p : 2^(r-2) = 2^(r-2-n) * 2^n := by rw [← pow_add]; congr 1; omega
  have q : 2^(r-1) = 2 * 2^(r-2) := by rw [← pow_succ']; congr 1; omega
  have pos : 0 < 2^n := by positivity
  rw [p, Nat.mul_div_cancel _ pos]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(n+1) by positivity)
  rw [e, q, p]
  ring

/-- The spanning sets inside the domains of all stars with `n` leaves. -/
theorem moment (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hn : 5 ≤ n) :
    ∑ P ∈ spanSets r a, ((#(extra P)).choose n : ℚ) = 2^(n+1) * r.choose 2 * (r-2).choose n *
      (((2^(r-2) + 2^(r-2)/2^n).choose a : ℚ) - (2^(r-2)).choose a) := by
  have inner : ∀ F ∈ stars r n, (#((domain F).powersetCard a |>.filter Spans) : ℚ) =
      ((2^(r-2) + 2^(r-2)/2^n).choose a : ℚ) - (2^(r-2)).choose a := by
    intro F hF
    have size := star_size hr hF
    obtain ⟨card, i, j, s, K, h⟩ := mem_stars.mp hF
    have e := spanning_subsets hr ha F
    rw [h.halves_eq (by omega), size, one_mul, show 2^(r-1)/2 = 2^(r-2) by
      rw [show r-1 = r-2+1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]] at e
    rw [← e]; push_cast; ring
  have each : ∀ P ∈ spanSets r a, ((#(extra P)).choose n : ℚ) = #((stars r n).filter fun F => F ⊆ extra P) := by
    intro P hP
    rw [← card_powersetCard]
    congr 2
    ext F
    rw [mem_powersetCard, mem_filter, mem_stars]
    constructor
    · rintro ⟨sub, card⟩
      obtain ⟨i, j, s, K, h⟩ := star_extra hr ha hP (by have := card_le_card sub; omega)
      obtain ⟨K', -, h⟩ := h.mono sub
      exact ⟨⟨card, i, j, s, K', h⟩, sub⟩
    · exact fun h => ⟨h.2, h.1.1⟩
  have swap : ∑ P ∈ spanSets r a, #((stars r n).filter fun F => F ⊆ extra P) =
      ∑ F ∈ stars r n, #((domain F).powersetCard a |>.filter Spans) := by
    simp only [card_eq_sum_ones]
    refine sum_comm' fun P F => ?_
    simp only [spanSets, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨sub, card⟩, sp⟩, hF, inside⟩
      exact ⟨⟨⟨fun x hx => mem_filter.mpr ⟨sub hx, fun f hf => ((mem_extra sp).mp (inside hf)).2 x hx⟩,
        card⟩, sp⟩, hF⟩
    · rintro ⟨⟨⟨sub, card⟩, sp⟩, hF⟩
      obtain ⟨-, i, j, s, K, h⟩ := mem_stars.mp hF
      exact ⟨⟨⟨fun x hx => (mem_filter.mp (sub hx)).1, card⟩, sp⟩, hF, fun f hf =>
        (mem_extra sp).mpr ⟨h.family.1 f hf, fun x hx => (mem_filter.mp (sub hx)).2 f hf⟩⟩
  rw [sum_congr rfl each, ← Nat.cast_sum, swap, Nat.cast_sum, sum_congr rfl inner, sum_const,
    stars_card (by omega), nsmul_eq_mul]
  push_cast
  ring

/-- Binomial inversion for one number. -/
theorem binomial_pick {m M t : ℕ} (hm : m ≤ M) :
    ∑ j ∈ range (M-t+1), (-1 : ℚ)^j * (t+j).choose t * m.choose (t+j) = if m = t then 1 else 0 := by
  by_cases h : t ≤ m
  · have e : ∀ j ∈ range (M-t+1), (-1 : ℚ)^j * (t+j).choose t * m.choose (t+j) =
        m.choose t * ((-1)^j * (m-t).choose j) := by
      intro j _
      have : m.choose (t+j) * (t+j).choose t = m.choose t * (m-t).choose j := by
        have := Nat.choose_mul (n := m) (Nat.le_add_right t j)
        rwa [Nat.add_sub_cancel_left] at this
      have : (m.choose (t+j) * (t+j).choose t : ℚ) = m.choose t * (m-t).choose j := by exact_mod_cast this
      linear_combination (-1 : ℚ)^j * this
    rw [sum_congr rfl e, ← mul_sum]
    have cut : ∑ j ∈ range (M-t+1), (-1 : ℚ)^j * (m-t).choose j =
        ∑ j ∈ range (m-t+1), (-1 : ℚ)^j * (m-t).choose j := by
      symm
      refine sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => ?_
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega), Nat.cast_zero, mul_zero]
    have alt := Int.alternating_sum_range_choose (n := m-t)
    have alt : ∑ j ∈ range (m-t+1), (-1 : ℚ)^j * (m-t).choose j = if m-t = 0 then 1 else 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) alt
    rw [cut, alt]
    by_cases g : m = t
    · subst g; simp
    · rw [ite_eq_right g, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun j _ => ?_
    rw [Nat.choose_eq_zero_of_lt (show m < t+j by omega), Nat.cast_zero, mul_zero]

theorem exact_extra (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (ht : 5 ≤ t) :
    (#{P ∈ spanSets r a | #(extra P) = t} : ℚ) = A r a t := by
  have pick : ∀ P ∈ spanSets r a, (if #(extra P) = t then (1 : ℚ) else 0) =
      ∑ j ∈ range (r-2-t+1), (-1 : ℚ)^j * (t+j).choose t * (#(extra P)).choose (t+j) := by
    intro P hP
    by_cases many : 5 ≤ #(extra P)
    · obtain ⟨i, j, s, K, h⟩ := star_extra hr ha hP many
      have := h.card_le
      rw [← h.card_eq] at this
      exact (binomial_pick (by omega)).symm
    · rw [ite_eq_right (by omega)]
      symm
      refine sum_eq_zero fun j _ => ?_
      rw [Nat.choose_eq_zero_of_lt (show #(extra P) < t+j by omega), Nat.cast_zero, mul_zero]
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_congr rfl pick, sum_comm, A, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, moment hr ha (by omega)]
  have c : ((r-2).choose (t+j) * (t+j).choose t : ℚ) = (r-2).choose t * (r-2-t).choose j := by
    have : (r-2).choose (t+j) * (t+j).choose t = (r-2).choose t * (r-2-t).choose j := by
      have := Nat.choose_mul (n := r-2) (Nat.le_add_right t j)
      rwa [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have p : (-2 : ℚ)^j = (-1)^j * 2^j := by rw [← mul_pow]; norm_num
  rw [p, show t+j+1 = t+1+j by ring, pow_add]
  linear_combination ((-1 : ℚ)^j * 2^(t+1) * 2^j * r.choose 2 *
    (((2^(r-2) + 2^(r-2)/2^(t+j)).choose a : ℚ) - (2^(r-2)).choose a)) * c

theorem extra_iff {P : Finset (Space r)} (sub : P ⊆ half r) (sp : Spans P) :
    (tests P).ncard = r+t ↔ #(extra P) = t := by rw [tests_ncard sub sp]; omega

theorem exact_sets : {P ∈ (half r).powersetCard a | Spans P ∧ (tests P).ncard = r+t} =
    {P ∈ spanSets r a | #(extra P) = t} := by
  ext P
  rw [spanSets, filter_filter, mem_filter, mem_filter]
  refine and_congr_right fun h => and_congr_right fun sp => ?_
  exact extra_iff (mem_powersetCard.mp h).1 sp

theorem exact_count (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (ht : 5 ≤ t) :
    (#{P ∈ (half r).powersetCard a | Spans P ∧ (tests P).ncard = r+t} : ℚ) = A r a t := by
  rw [exact_sets, exact_extra hr ha ht]

theorem formula_five {u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (ht : 5 ≤ t) (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      A r a t * (t.choose u / ((u+1) * 2^u)) := by
  have pos : 0 < 2^(r-1) := by positivity
  rw [bases (by omega) (by omega) (by omega), exact_sets, ← exact_extra hr ha ht,
    sum_congr rfl (g := fun _ => (t.choose u / ((u+1) * 2^u) : ℚ)), sum_const, nsmul_eq_mul]
  · have f1 : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have f2 : (a ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    have f3 : ((r+u)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · intro P hP
    obtain ⟨hP, card⟩ := mem_filter.mp hP
    obtain ⟨i, j, s, K, h⟩ := star_extra hr ha hP (by omega)
    obtain ⟨hP, sp⟩ := mem_filter.mp hP
    rw [tests_eq (mem_powersetCard.mp hP).1 sp, h.ratio (by omega), card]

end SignProjection.Spanning
