module

public import Review.ExpansionLinkProof.SquaresStatement
public import Mathlib.Tactic

@[expose] public section

/-! # Closed forms of the counts for squares -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSquares

open Finset

/-- Six surjection numbers in closed form, from the recurrence of the Stirling numbers. -/
theorem stirling_closed (n : ℕ) :
    ((n+1).stirlingSecond 1 : ℚ) = 1 ∧
    ((n+1).stirlingSecond 2 : ℚ) = 2^n - 1 ∧
    ((n+1).stirlingSecond 3 : ℚ) = (3*3^n - 6*2^n + 3)/6 ∧
    ((n+1).stirlingSecond 4 : ℚ) = (4*(2^n)^2 - 12*3^n + 12*2^n - 4)/24 ∧
    ((n+1).stirlingSecond 5 : ℚ) = (5*5^n - 20*(2^n)^2 + 30*3^n - 20*2^n + 5)/120 ∧
    ((n+1).stirlingSecond 6 : ℚ) =
      (6*(2^n*3^n) - 30*5^n + 60*(2^n)^2 - 60*3^n + 30*2^n - 6)/720 := by
  induction n with
  | zero => norm_num [Nat.stirlingSecond]
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    have h (k : ℕ) : ((n+1+1).stirlingSecond (k+1) : ℚ) =
        (k+1) * (n+1).stirlingSecond (k+1) + (n+1).stirlingSecond k := by
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h 0, h₁, Nat.stirlingSecond_succ_zero]
      norm_num
    · rw [h 1, h₁, h₂]
      push_cast
      ring
    · rw [h 2, h₂, h₃]
      push_cast
      ring
    · rw [h 3, h₃, h₄]
      push_cast
      ring
    · rw [h 4, h₄, h₅]
      push_cast
      ring
    · rw [h 5, h₅, h₆]
      push_cast
      ring

/-- The number of signed partitions with the power of two multiplied out. -/
theorem W_closed (a t : ℕ) : (W a t : ℚ) = 2^t * t.stirlingSecond a / 2^a := by
  unfold W
  split
  · next h =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    push_cast
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp
  · next h =>
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    simp

variable (n : ℕ)

theorem w₁ : (W 1 (n+1) : ℚ) = 2^n := by
  rw [W_closed, (stirling_closed n).1]; ring
theorem w₂ : (W 2 (n+1) : ℚ) = 2^n * (2^n - 1) / 2 := by
  rw [W_closed, (stirling_closed n).2.1]; ring
theorem w₃ : (W 3 (n+1) : ℚ) = 2^n * (3^n - 2*2^n + 1) / 8 := by
  rw [W_closed, (stirling_closed n).2.2.1]; ring
theorem w₄ : (W 4 (n+1) : ℚ) = 2^n * ((2^n)^2 - 3*3^n + 3*2^n - 1) / 48 := by
  rw [W_closed, (stirling_closed n).2.2.2.1]; ring
theorem w₅ : (W 5 (n+1) : ℚ) = 2^n * (5^n - 4*(2^n)^2 + 6*3^n - 4*2^n + 1) / 384 := by
  rw [W_closed, (stirling_closed n).2.2.2.2.1]; ring
theorem w₆ : (W 6 (n+1) : ℚ) =
    2^n * (2^n*3^n - 5*5^n + 10*(2^n)^2 - 10*3^n + 5*2^n - 1) / 3840 := by
  rw [W_closed, (stirling_closed n).2.2.2.2.2]; ring

theorem small_values : W 1 1 = 1 ∧ W 1 2 = 2 ∧ W 1 3 = 4 ∧ W 1 4 = 8 ∧ W 2 2 = 1 ∧ W 2 3 = 6 ∧
    W 2 4 = 28 ∧ W 3 3 = 1 ∧ W 3 4 = 12 ∧ W 4 4 = 1 := by
  norm_num [W, Nat.stirlingSecond]

theorem q₂ : (Q₂ (n+1) : ℚ) = 4*(2^n)^2 - 4*2^n := by
  obtain ⟨_, h, _⟩ := small_values
  unfold Q₂ low Q₁
  push_cast
  rw [h, w₁]
  push_cast
  ring

theorem Q₂_values : Q₂ 2 = 8 ∧ Q₂ 3 = 48 ∧ Q₂ 4 = 224 := by
  norm_num [Q₂, low, Q₁, W, Nat.stirlingSecond]

theorem q₃ : (Q₃ (n+1) : ℚ) = 8*(2^n)^3 - 24*(2^n)^2 + 16*2^n := by
  obtain ⟨_, _, h, _, _, h', _⟩ := small_values
  obtain ⟨v, v', _⟩ := Q₂_values
  unfold Q₃ low
  push_cast
  rw [h, h', v, v', q₂, w₁, w₂]
  unfold Q₁
  push_cast
  ring

theorem Q₃_values : Q₃ 3 = 192 ∧ Q₃ 4 = 2688 := by
  obtain ⟨v, v', v''⟩ := Q₂_values
  norm_num [Q₃, low, Q₁, W, Nat.stirlingSecond, v, v', v'']

theorem Q₄_value : Q₄ 4 = 22272 := by
  obtain ⟨v, v', v''⟩ := Q₂_values
  obtain ⟨u, u'⟩ := Q₃_values
  norm_num [Q₄, low, Q₁, W, Nat.stirlingSecond, v, v', v'', u, u']

theorem q₄ : (Q₄ (n+1) : ℚ) =
    16*(2^n)^4 - 96*(2^n)^3 + 272*(2^n)^2 - 144*2^n - 48*(2^n*3^n) := by
  obtain ⟨_, _, _, h, _, _, h', _, h'', _⟩ := small_values
  obtain ⟨v, _, v'⟩ := Q₂_values
  obtain ⟨u, u'⟩ := Q₃_values
  unfold Q₄ low
  push_cast
  rw [h, h', h'', v, v', u, u', q₂, q₃, w₁, w₂, w₃]
  unfold Q₁
  push_cast
  ring

/-- Powers of the ten bases as polynomials in the powers of 2, 3 and 5. -/
theorem powers : (4:ℚ)^n = (2^n)^2 ∧ (6:ℚ)^n = 2^n*3^n ∧ (8:ℚ)^n = (2^n)^3 ∧ (9:ℚ)^n = (3^n)^2 ∧
    (10:ℚ)^n = 2^n*5^n ∧ (12:ℚ)^n = (2^n)^2*3^n ∧ (15:ℚ)^n = 3^n*5^n ∧ (16:ℚ)^n = (2^n)^4 ∧
    (18:ℚ)^n = 2^n*(3^n)^2 ∧ (20:ℚ)^n = (2^n)^2*5^n ∧ (24:ℚ)^n = (2^n)^3*3^n ∧
    (25:ℚ)^n = (5^n)^2 ∧ (30:ℚ)^n = 2^n*3^n*5^n ∧ (32:ℚ)^n = (2^n)^5 := by
  simp only [← mul_pow, ← pow_mul, Nat.mul_comm n]
  simp only [pow_mul, ← mul_pow]
  norm_num

theorem scale : (2:ℚ)^(2*n+1) = 2*(2^n)^2 := by
  rw [pow_succ', Nat.mul_comm 2 n, pow_mul]

theorem three_agree : (rankThree (n+1) (n+1) : ℚ) = 2^(2*n+1) * A401073 n := by
  obtain ⟨p₄, p₆, p₈, p₉, p₁₀, p₁₂, _⟩ := powers n
  unfold rankThree low A401073
  push_cast
  rw [Q₃_values.1, q₃, w₃, p₄, scale, pow_succ 2 n]
  push_cast
  ring

theorem four_agree : (rankFour (n+1) (n+1) : ℚ) = 2^(2*n+1) * A401074 n := by
  obtain ⟨p₄, p₆, p₈, _⟩ := powers n
  unfold rankFour low A401074 N₃ N₁ N₂ N₄ N₅ F₁ F₂ F₃ F₄ F₅
  push_cast
  rw [Q₄_value, q₄, w₄, w₅, w₆, p₄, p₆, p₈, scale]
  push_cast
  ring

theorem second_formula : A401073 n =
    12^n - 2*8^n - (3/2)*9^n + 3*6^n + 4^n - 3^n - 2^n + 1/2 := by
  obtain ⟨p₄, p₆, p₈, p₉, p₁₀, p₁₂, _⟩ := powers n
  unfold A401073
  rw [p₄, p₆, p₈, p₉, p₁₂, pow_succ]
  ring

theorem third_formula : A401073 n =
    (n+1).stirlingSecond 3 * (2 * n.stirlingSecond 2 * (2 * n.stirlingSecond 2 + 1) +
      6 * (n+1).stirlingSecond 4) := by
  cases n with
  | zero => norm_num [A401073, Nat.stirlingSecond]
  | succ n =>
    rw [(stirling_closed (n+1)).2.2.1, (stirling_closed (n+1)).2.2.2.1, (stirling_closed n).2.1]
    unfold A401073
    rw [(powers (n+1)).1]
    ring

theorem song_formula : A401074 n = (8*32^n + 30*30^n - 75*25^n - 144*24^n + 300*20^n + 180*18^n
      - 140*16^n - 300*15^n + 96*12^n + 150*10^n - 72*9^n - 112*8^n + 138*6^n - 30*5^n - 8*4^n
      - 36*3^n + 14*2^n + 1)/24 := by
  obtain ⟨p₄, p₆, p₈, p₉, p₁₀, p₁₂, p₁₅, p₁₆, p₁₈, p₂₀, p₂₄, p₂₅, p₃₀, p₃₂⟩ := powers n
  unfold A401074 N₃ N₁ N₂ N₄ N₅ F₁ F₂ F₃ F₄ F₅
  rw [p₄, p₆, p₈, p₉, p₁₀, p₁₂, p₁₅, p₁₆, p₁₈, p₂₀, p₂₄, p₂₅, p₃₀, p₃₂]
  ring

theorem small_zero : A401073 0 = 0 ∧ A401073 1 = 0 ∧ A401074 0 = 0 ∧ A401074 1 = 0 ∧ A401074 2 = 0 := by
  norm_num [A401073, A401074, N₃, N₁, N₂, N₄, N₅, F₁, F₂, F₃, F₄, F₅]

theorem values_two : (List.range 21).map A401073 = terms73.map (Nat.cast : ℕ → ℚ) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, terms73]
  norm_num [A401073]

theorem values_three : (List.range 18).map A401074 = terms74.map (Nat.cast : ℕ → ℚ) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, terms74]
  norm_num [A401074, N₃, N₁, N₂, N₄, N₅, F₁, F₂, F₃, F₄, F₅]

end FiniteMath.Verification.ExpansionLinkSquares
end
