module

public import Review.ExpansionSuppProof.Counting

@[expose] public section

/-! # The coefficients at deficiency two and three -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction
open scoped Classical

variable {m d : ℕ}

theorem choose_pair (n s : ℕ) : (n + 1).choose 2 * n.choose s =
    (s + 2).choose 2 * (n + 1).choose (s + 2) + (s + 1).choose 2 * (n + 1).choose (s + 1) := by
  rcases lt_or_ge n s with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n + 1 < s + 2),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < s + 1), mul_zero, mul_zero, mul_zero, add_zero]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := Nat.add_one_mul_choose_eq (s + t) s
  have h2 := Nat.choose_succ_right_eq (s + t + 1) (s + 1)
  rw [show s + t + 1 - (s + 1) = t by omega] at h2
  have two (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by
      rw [mul_comm]
      exact (Nat.even_mul_succ_self k).two_dvd)
  have h3 := two (s + t)
  have h4 := two (s + 1)
  have h5 := two s
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  zify at *
  linear_combination ((s + t).choose s : ℤ) * h3 - ((s + t + 1).choose (s + 2) : ℤ) * h4 -
    ((s + t + 1).choose (s + 1) : ℤ) * h5 + ((s : ℤ) + t) * h1 - ((s : ℤ) + 1) * h2

theorem stirling_two (n : ℕ) : Nat.stirlingSecond (n + 2) n =
    (n + 2).choose 3 + 3 * (n + 2).choose 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 from rfl, Nat.stirlingSecond_succ_succ, ih,
      Nat.stirlingSecond_succ_self_left, Nat.choose_succ_succ (n + 2) 2,
      Nat.choose_succ_succ (n + 2) 3]
    have h := Nat.choose_succ_right_eq (n + 2) 2
    rw [show n + 2 - 2 = n by omega] at h
    simp only [Nat.succ_eq_add_one] at h ⊢
    linarith

/-- The number of listed spaces of a given mass, summed over the rows. -/
theorem card_mass (hd : d ≤ m) (x : ℝ) :
    ((strict m d).filter fun V => 2 ^ d * fair V = x).card =
      ∑ R ∈ (rows d).filter (fun R => R.mass = x),
        Nat.stirlingSecond m (m - d + R.rank) * 2 ^ (d - R.rank) *
          (m - d + R.rank).choose R.size * R.number := by
  have h := sum_rows hd fun f => if 2 ^ d * f = x then 1 else 0
  have hz (R : Row) : (2 : ℝ) ^ d * (R.mass / 2 ^ d) = R.mass :=
    mul_div_cancel₀ _ (by positivity)
  simp only [hz, mul_ite, mul_one, mul_zero] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← sum_filter] at h
  exact_mod_cast h

theorem rows_two : rows 2 = {.empty, .circuit 0, .circuit 1, .circuit 2, .apart, .meeting,
    .pairs 0} := by
  ext R
  rw [mem_rows]
  cases R with
  | circuit i => fin_cases i <;> simp [Row.rank]
  | pairs t => simp [Row.rank]
  | _ => simp [Row.rank]

theorem rows_three : rows 3 = {.empty, .circuit 0, .circuit 1, .circuit 2, .apart, .meeting,
    .pairs 0, .pairs 1} := by
  ext R
  rw [mem_rows]
  cases R with
  | circuit i => fin_cases i <;> simp [Row.rank]
  | pairs t =>
    simp only [Row.rank, mem_insert, mem_singleton, reduceCtorEq, Row.pairs.injEq, false_or]
    omega
  | _ => simp [Row.rank]

theorem mass_values : Row.mass .empty = 1 ∧ Row.mass (.circuit 0) = 3/4 ∧
    Row.mass (.circuit 1) = 5/8 ∧ Row.mass (.circuit 2) = 35/64 ∧ Row.mass .apart = 9/16 ∧
    Row.mass .meeting = 9/16 ∧ Row.mass (.pairs 0) = 5/8 ∧ Row.mass (.pairs 1) = 9/16 := by
  have h4 : (2 * (0 + 2)).choose (0 + 2) = 6 := by decide
  have h6 : (2 * (1 + 2)).choose (1 + 2) = 20 := by decide
  have h8 : (2 * (2 + 2)).choose (2 + 2) = 70 := by decide
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · change (((2 * (0 + 2)).choose (0 + 2) : ℕ) : ℝ) / 2 ^ (2 * (0 + 2) - 1) = 3/4
    rw [h4]
    norm_num
  · change (((2 * (1 + 2)).choose (1 + 2) : ℕ) : ℝ) / 2 ^ (2 * (1 + 2) - 1) = 5/8
    rw [h6]
    norm_num
  · change (((2 * (2 + 2)).choose (2 + 2) : ℕ) : ℝ) / 2 ^ (2 * (2 + 2) - 1) = 35/64
    rw [h8]
    norm_num
  · norm_num [Row.mass]
  · norm_num [Row.mass]

theorem number_values : Row.number .empty = 1 ∧ Row.number (.circuit 0) = 8 ∧
    Row.number (.circuit 1) = 32 ∧ Row.number (.circuit 2) = 128 ∧ Row.number .apart = 2240 ∧
    Row.number .meeting = 4480 ∧ Row.number (.pairs 0) = 480 ∧
    Row.number (.pairs 1) = 13440 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide +kernel

/-- One circuit with one copy, or more generally one deleted copy. -/
theorem one_copy (hm : 1 ≤ m) (s u : ℕ) :
    Nat.stirlingSecond m (m - 1) * 2 ^ 1 * (m - 1).choose s * u =
      2 * u * ((s + 2).choose 2 * m.choose (s + 2) + (s + 1).choose 2 * m.choose (s + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, Nat.stirlingSecond_succ_self_left, ← choose_pair]
  ring

theorem two_coefficients (hm : 2 ≤ m) :
    ((strict m 2).filter fun V => 2 ^ 2 * fair V = 1).card =
      12 * m.choose 4 + 4 * m.choose 3 ∧
    ((strict m 2).filter fun V => 2 ^ 2 * fair V = 3/4).card =
      240 * m.choose 6 + 160 * m.choose 5 ∧
    ((strict m 2).filter fun V => 2 ^ 2 * fair V = 5/8).card =
      1792 * m.choose 8 + 1344 * m.choose 7 + 480 * m.choose 6 ∧
    ((strict m 2).filter fun V => 2 ^ 2 * fair V = 9/16).card =
      2240 * m.choose 8 + 4480 * m.choose 7 ∧
    ((strict m 2).filter fun V => 2 ^ 2 * fair V = 35/64).card =
      11520 * m.choose 10 + 9216 * m.choose 9 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := mass_values
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := number_values
  have e1 : m - 2 + 1 = m - 1 := by omega
  have e2 : m - 2 + 2 = m := by omega
  have hs : Nat.stirlingSecond m (m - 2) = m.choose 3 + 3 * m.choose 4 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact stirling_two n
  have f1 : ((rows 2).filter fun R => R.mass = 1) = {.empty} := by
    rw [rows_two]
    simp only [filter_insert, filter_singleton, a1, a2, a3, a4, a5, a6, a7]
    norm_num
  have f2 : ((rows 2).filter fun R => R.mass = 3/4) = {.circuit 0} := by
    rw [rows_two]
    simp only [filter_insert, filter_singleton, a1, a2, a3, a4, a5, a6, a7]
    norm_num
  have f3 : ((rows 2).filter fun R => R.mass = 5/8) = {.circuit 1, .pairs 0} := by
    rw [rows_two]
    simp only [filter_insert, filter_singleton, a1, a2, a3, a4, a5, a6, a7]
    norm_num
  have f4 : ((rows 2).filter fun R => R.mass = 9/16) = {.apart, .meeting} := by
    rw [rows_two]
    simp only [filter_insert, filter_singleton, a1, a2, a3, a4, a5, a6, a7]
    norm_num
  have f5 : ((rows 2).filter fun R => R.mass = 35/64) = {.circuit 2} := by
    rw [rows_two]
    simp only [filter_insert, filter_singleton, a1, a2, a3, a4, a5, a6, a7]
    norm_num
  have g1 := one_copy (by omega : 1 ≤ m) 4 8
  have g2 := one_copy (by omega : 1 ≤ m) 6 32
  have g3 := one_copy (by omega : 1 ≤ m) 8 128
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [card_mass hm]
  · rw [f1, sum_singleton, b1]
    simp only [Row.rank, Row.size, add_zero, hs, Nat.choose_zero_right]
    ring
  · rw [f2, sum_singleton, b2]
    change Nat.stirlingSecond m (m - 2 + 1) * 2 ^ 1 * (m - 2 + 1).choose 4 * 8 = _
    rw [e1, g1]
    norm_num [Nat.choose]
    ring
  · rw [f3, sum_pair (by simp), b3, b7]
    change Nat.stirlingSecond m (m - 2 + 1) * 2 ^ 1 * (m - 2 + 1).choose 6 * 32 +
      Nat.stirlingSecond m (m - 2 + 2) * 2 ^ 0 * (m - 2 + 2).choose 6 * 480 = _
    rw [e1, e2, g2, Nat.stirlingSecond_self]
    norm_num [Nat.choose]
    ring
  · rw [f4, sum_pair (by simp), b5, b6]
    change Nat.stirlingSecond m (m - 2 + 2) * 2 ^ 0 * (m - 2 + 2).choose 8 * 2240 +
      Nat.stirlingSecond m (m - 2 + 2) * 2 ^ 0 * (m - 2 + 2).choose 7 * 4480 = _
    rw [e2, Nat.stirlingSecond_self]
    ring
  · rw [f5, sum_singleton, b4]
    change Nat.stirlingSecond m (m - 2 + 1) * 2 ^ 1 * (m - 2 + 1).choose 8 * 128 = _
    rw [e1, g3]
    norm_num [Nat.choose]
    ring

theorem two_masses {V : Space m} (hV : V ∈ strict m 2) : 2 ^ 2 * fair V = 1 ∨
    2 ^ 2 * fair V = 3/4 ∨ 2 ^ 2 * fair V = 5/8 ∨ 2 ^ 2 * fair V = 9/16 ∨
      2 ^ 2 * fair V = 35/64 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := mass_values
  obtain ⟨R, h1, -, -, h4⟩ := listed_row hV
  have h := mem_rows.mpr h1
  rw [rows_two] at h
  simp only [mem_insert, mem_singleton] at h
  rw [h4]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl a1
  · exact Or.inr (Or.inl a2)
  · exact Or.inr (Or.inr (Or.inl a3))
  · exact Or.inr (Or.inr (Or.inr (Or.inr a4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a6)))
  · exact Or.inr (Or.inr (Or.inl a7))

theorem three_coefficient (hm : 3 ≤ m) :
    ((strict m 3).filter fun V => 2 ^ 3 * fair V = 9/16).card =
      264320 * m.choose 8 + 483840 * m.choose 9 + 201600 * m.choose 10 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := mass_values
  obtain ⟨-, -, -, -, b5, b6, -, b8⟩ := number_values
  have e1 : m - 3 + 2 = m - 1 := by omega
  have e2 : m - 3 + 3 = m := by omega
  have f : ((rows 3).filter fun R => R.mass = 9/16) = {.apart, .meeting, .pairs 1} := by
    rw [rows_three]
    simp only [filter_insert, filter_singleton, a1, a2, a3, a4, a5, a6, a7, a8]
    norm_num
  have g1 := one_copy (by omega : 1 ≤ m) 8 2240
  have g2 := one_copy (by omega : 1 ≤ m) 7 4480
  rw [card_mass hm, f, sum_insert (by simp), sum_pair (by simp), b5, b6, b8]
  change Nat.stirlingSecond m (m - 3 + 2) * 2 ^ 1 * (m - 3 + 2).choose 8 * 2240 +
    (Nat.stirlingSecond m (m - 3 + 2) * 2 ^ 1 * (m - 3 + 2).choose 7 * 4480 +
      Nat.stirlingSecond m (m - 3 + 3) * 2 ^ 0 * (m - 3 + 3).choose 8 * 13440) = _
  rw [e1, e2, g1, g2, Nat.stirlingSecond_self]
  norm_num [Nat.choose]
  ring

end FiniteMath.Boundary.Expansion.Supp
end
