module

public import Review.MarginTailProof.Color

@[expose] public section

/-! # The exponent in the fixed-phase tail -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood
open scoped Classical

variable {n d s h k m c J : ℕ} {M L δ p Δ : ℝ}

/-- Half the even order of the moment. -/
def order (L : ℝ) (n d t : ℕ) := ⌊L * n / (2 * gap n d t)⌋₊

lemma gap_upper (hδ : 0 < δ) (p0 : 0 < p) (p3 : p < 1) (hd : (d : ℝ) = p * n)
    (hs : MarginSingle.top δ p n ≤ s) : gap n d (s + 1) ≤ δ * n := by
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (degree_le p3.le hd)
  have l := (Real.log_le_iff_le_exp b0).2 (MarginLower.choose_le_exp p0 p3 hd)
  have l2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have a := Nat.lt_floor_add_one ((1 - δ) * n * Real.binEntropy p / Real.log 2)
  have c : (MarginSingle.top δ p n : ℝ) ≤ s := by exact_mod_cast hs
  have r : (1 - δ) * n * Real.binEntropy p ≤ ((s + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← div_le_iff₀ l2, Nat.cast_add, Nat.cast_one]
    exact a.le.trans (add_le_add c le_rfl)
  have h0 : 0 ≤ δ * n := by positivity
  have e := mul_le_of_le_one_right h0 (entropy_le_one p)
  unfold gap
  linarith

lemma order_bounds (hn : 1 ≤ n) (lg : L ≤ Real.log n)
    (lt : 1 ≤ last n d) (hs : s + 1 ≤ last n d)
    (L0 : 0 < L) (small : δ * (J + 1) ≤ 0.0001 * L)
    (g : gap n d (s + 1) ≤ δ * n) :
    let m := order L n d (s + 1)
    1 ≤ m ∧ J ≤ m ∧ 2 * m ≤ n ∧
    0.999 * L * n ≤ (2 * m : ℝ) * gap n d (s + 1) ∧
    (2 * m : ℝ) * gap n d (s + 1) ≤ L * n ∧ J * gap n d (s + 1) ≤ 0.01 * L * n := by
  intro m
  let D := gap n d (s + 1)
  have a : 16 * Real.log n ≤ D := (gap_bounds hn lt hs).1
  have D0 : 0 < D := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have r : ((J : ℝ) + 1) * D ≤ 0.0001 * L * n := by
    have := mul_le_mul_of_nonneg_left g (show 0 ≤ (J : ℝ) + 1 by positivity)
    change D ≤ _ at g
    linarith [mul_le_mul_of_nonneg_left g (show 0 ≤ (J : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_right small n0.le]
  have Lpos := mul_pos L0 n0
  have dj : 0 ≤ J * D := by positivity
  have upper : (m : ℝ) * (2 * D) ≤ L * n :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have lower : L * n < ((m : ℝ) + 1) * (2 * D) :=
    (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
  have bot : (0.999 : ℝ) * L * n ≤ 2 * m * D := by linarith
  have mge : ((J : ℝ) + 1) ≤ m := (mul_le_mul_iff_left₀ D0).1 (by linarith)
  have big : J + 1 ≤ m := by exact_mod_cast mge
  have mlt : (2 * m : ℝ) ≤ n :=
    (mul_le_mul_iff_left₀ D0).1 (by linarith [mul_le_mul_of_nonneg_left (show L ≤ D by linarith) n0.le])
  exact ⟨by omega, by omega, by exact_mod_cast mlt, bot, by change _ * D ≤ _; linarith,
    by change _ * D ≤ _; linarith⟩

lemma amount_le (hn : 1 ≤ n) (hM : 0 < M) (hc : 1 ≤ c) (hm : 1 ≤ m) (hj : J ≤ m)
    (lg : 1000 * ((c : ℝ) + k + 10) ≤ Real.log n)
    (gap : 16 * Real.log n ≤ Δ) (ml : Δ ≤ Real.log M)
    (lower : 0.999 * L * n ≤ 2 * m * Δ) (upper : 2 * m * Δ ≤ L * n)
    (small : J * Δ ≤ 0.01 * L * n) :
    amount n m J k c M ≤ Real.exp (-(0.19 * L * n)) * ((2 : ℝ) ^ (k + 1)) ^ n *
      (M * Real.exp (-(0.256 * Δ))) ^ (2 * m) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have c0 : (0 : ℝ) < c := by linarith
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have mj : (J : ℝ) ≤ m := by exact_mod_cast hj
  have m0 := Nat.cast_nonneg (α := ℝ) m
  have k0 := Nat.cast_nonneg (α := ℝ) k
  have J0 := Nat.cast_nonneg (α := ℝ) J
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have cl : Real.log c ≤ c := by linarith [Real.log_le_sub_one_of_pos c0]
  have overhead : (2 * (m : ℝ) + 1) * Real.log c +
      (2 * m + (m + J) + (2 * m) * k + (k + 1)) * Real.log 2 ≤ 0.01 * L * n := by
    have t := mul_le_mul_of_nonneg_left cl (show 0 ≤ 2 * (m : ℝ) + 1 by positivity)
    have b := mul_le_mul_of_nonneg_left l2
      (show 0 ≤ 2 * (m : ℝ) + (m + J) + 2 * m * k + (k + 1) by positivity)
    linarith only [t, b, mj, m1, m0, mul_le_mul_of_nonneg_right m1 c0.le,
      mul_le_mul_of_nonneg_right m1 k0, mul_le_mul_of_nonneg_left lg m0,
      mul_le_mul_of_nonneg_left gap m0, upper, mul_nonneg m0 k0, mul_nonneg m0 c0.le]
  have save : (m - J : ℝ) * (Real.log M - Real.log n) ≥ (15 / 16) * (m - J) * Δ := by
    linarith [mul_le_mul_of_nonneg_left ml (sub_nonneg.2 mj),
      mul_le_mul_of_nonneg_left gap (sub_nonneg.2 mj)]
  unfold amount
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_exp]
  rw [Nat.cast_sub hj]
  push_cast
  linarith only [overhead, save, lower, upper, small, mul_nonneg m0 (show 0 ≤ Δ by
    linarith [Real.log_natCast_nonneg n])]

end MarginPoly.Tail
