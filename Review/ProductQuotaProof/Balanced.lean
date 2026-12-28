module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.ProductQuotaProof.TwoRuns

@[expose] public section

/-! # The largest smaller count -/

noncomputable section
namespace SignProjection.Quota

open Real

/-- The largest smaller count of a word with `m` letters. -/
def Best (m M : ℕ) : Prop :=
  (∀ w : List Bool, w.length = m → min (run w (1,1)).1 (run w (1,1)).2 ≤ M) ∧
    ∃ w : List Bool, w.length = m ∧ min (run w (1,1)).1 (run w (1,1)).2 = M

/-- The exponent `x_m`. -/
def centre (m : ℕ) : ℝ := (m + logb 2 (m/2)) / 2

/-- The distance to the nearest integer. -/
def off (m : ℕ) : ℝ := |centre m - round (centre m)|

/-- The leading term. -/
def lead (m : ℕ) : ℝ := (2 : ℝ) ^ (centre m - off m)

theorem lead_pos (m : ℕ) : 0 < lead m := rpow_pos_of_pos (by norm_num) _

theorem two_centre {m : ℕ} (pos : 0 < m) : (2 : ℝ) ^ (2 * centre m) = m/2 * 2^m := by
  have h : (0 : ℝ) < m/2 := by positivity
  rw [centre, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), rpow_add (by norm_num), rpow_natCast,
    rpow_logb (by norm_num) (by norm_num) h, mul_comm]

theorem off_le (m : ℕ) (n : ℕ) : off m ≤ |centre m - n| := by
  have := round_le (centre m) n
  simpa [off] using this

theorem off_half (m : ℕ) : off m ≤ 1/2 := abs_sub_round _

/-- The two counts of two runs in terms of the centre. -/
theorem first_count {m q : ℕ} (pos : 0 < m) (hq : q ≤ m) :
    (((twoRun m q).1 : ℕ) : ℝ) = (q+1) / (m/2) * 2 ^ (2 * centre m - q) := by
  have h : (0 : ℝ) < m := by exact_mod_cast pos
  rw [rpow_sub (by norm_num), two_centre pos, rpow_natCast]
  simp only [twoRun, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_sub₀ _ (by norm_num) hq]
  field_simp

theorem lower {m : ℕ} (two : 2 ≤ m) :
    ∃ q ≤ m, lead m ≤ (twoRun m q).1 ∧ lead m ≤ (twoRun m q).2 := by
  have mp : (2 : ℝ) ≤ m := by exact_mod_cast two
  have log0 : 0 ≤ logb 2 ((m : ℝ)/2) := logb_nonneg (by norm_num) (by linarith)
  have log1 : logb 2 ((m : ℝ)/2) ≤ m - 1 := by
    rw [logb_le_iff_le_rpow (by norm_num) (by linarith), rpow_sub (by norm_num), rpow_natCast,
      rpow_one]
    have : (m : ℝ) ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  have near := abs_sub_round (centre m)
  rw [abs_le] at near
  have c0 : (m : ℝ)/2 ≤ centre m := by unfold centre; linarith
  have c1 : centre m ≤ m - 1/2 := by unfold centre; linarith
  have r0 : (0 : ℝ) ≤ round (centre m) := by linarith
  have r0' : 0 ≤ round (centre m) := by exact_mod_cast r0
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le r0'
  have hq' : (round (centre m) : ℝ) = q := by rw [hq]; rfl
  have qm : q ≤ m := by
    have : (q : ℝ) ≤ m := by rw [← hq']; linarith
    exact_mod_cast this
  have o : off m = |centre m - q| := by rw [off, hq']
  refine ⟨q, qm, ?_, ?_⟩
  · rw [first_count (by omega) qm]
    have one : 1 ≤ ((q : ℝ)+1) / (m/2) := by
      rw [le_div_iff₀ (by linarith), ← hq']; linarith
    calc lead m ≤ 2 ^ (2 * centre m - q) := by
          refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := neg_abs_le (centre m - q)
          rw [o]; linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) one
  · calc lead m ≤ 2 ^ (q : ℝ) := by
          refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := le_abs_self (centre m - q)
          rw [o]; linarith
      _ = 2^q := rpow_natCast _ _
      _ ≤ _ := by simp [twoRun]

theorem first_antitone {m q q' : ℕ} (h : q ≤ q') (hm : q' ≤ m) :
    (twoRun m q').1 ≤ (twoRun m q).1 := by
  induction q', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine le_trans ?_ (ih (by omega))
    simp only [twoRun]
    rw [show m - n = (m - (n+1)) + 1 by omega, pow_succ]
    nlinarith [Nat.zero_le (n * 2^(m-(n+1)))]

theorem square_le_pow {q : ℕ} (h : 12 ≤ q) : (5*q)^2 ≤ 2^q := by
  induction q, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2]; nlinarith

/-- No pair of two runs is better than the leading term, up to a factor close to one. -/
theorem upper {m q : ℕ} (large : 60 ≤ m) (big : m ≤ 5 * q) (hq : q ≤ m) :
    ((twoRun m q).1 : ℝ) ≤ (1 + 6 * (log m / m)) * lead m ∨
      ((twoRun m q).2 : ℝ) ≤ (1 + 6 * (log m / m)) * lead m := by
  have mp : (60 : ℝ) ≤ m := by exact_mod_cast large
  have one : 1 ≤ log m := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_d9
    linarith
  have ln : 0 ≤ log m / m := by positivity
  have lp := lead_pos m
  rcases le_or_gt (q : ℝ) (centre m) with c | c
  · right
    have e1 : (2 : ℝ)^q ≤ lead m := by
      rw [← rpow_natCast]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := off_le m q
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    have s : (m : ℝ)^2 ≤ 2^q := by
      have := (Nat.pow_le_pow_left big 2).trans (square_le_pow (by omega))
      exact_mod_cast this
    have e2 : (m : ℝ) ≤ log m / m * 2^q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    have cast : (((twoRun m q).2 : ℕ) : ℝ) ≤ 2^q + m := by
      have : (twoRun m q).2 ≤ 2^q + m := Nat.add_le_add_left (Nat.sub_le _ _) _
      exact_mod_cast this
    calc _ ≤ (2 : ℝ)^q + m := cast
      _ ≤ (1 + 6 * (log m / m)) * 2^q := by nlinarith [mul_nonneg ln (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) q)]
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by linarith)
  · left
    have log0 : 0 ≤ logb 2 ((m : ℝ)/2) := logb_nonneg (by norm_num) (by linarith)
    have c0 : 0 ≤ centre m := by unfold centre; positivity
    let q0 := ⌈centre m⌉₊
    have h0 : q0 ≤ q := Nat.ceil_le.2 c.le
    have h1 : centre m ≤ q0 := Nat.le_ceil _
    have h2 : (q0 : ℝ) < centre m + 1 := Nat.ceil_lt_add_one c0
    have le : ((twoRun m q).1 : ℝ) ≤ (twoRun m q0).1 := by exact_mod_cast first_antitone h0 hq
    refine le.trans ?_
    rw [first_count (by omega) (h0.trans hq)]
    have l2 := log_two_gt_d9
    have lb : logb 2 ((m : ℝ)/2) ≤ 2 * log m := by
      rw [logb, div_le_iff₀ (by linarith)]
      have : log ((m : ℝ)/2) ≤ log m := log_le_log (by linarith) (by linarith)
      nlinarith
    have r : ((q0 : ℝ)+1) / (m/2) ≤ 1 + 6 * (log m / m) := by
      have e : 1 + 6 * (log m / m) = (m/2 + 3 * log m) / (m/2) := by
        field_simp; ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : centre m = m/2 + logb 2 ((m : ℝ)/2) / 2 := by unfold centre; ring
      linarith
    have p : (2 : ℝ) ^ (2 * centre m - q0) ≤ lead m := by
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := off_le m q0
      rw [abs_of_nonpos (by linarith)] at this
      linarith
    exact mul_le_mul r p (by positivity) (by linarith)

/-- The largest smaller count up to a relative error of order `log m / m`. -/
theorem best_bounds : ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ m, N ≤ m → ∀ M, Best m M →
    lead m ≤ M ∧ (M : ℝ) ≤ (1 + C * (log m / m)) * lead m := by
  obtain ⟨N, hN⟩ := eventually_large
  refine ⟨1686, max N 60, by norm_num, fun m hm M best => ?_⟩
  have large := hN m ((le_max_left _ _).trans hm)
  have m60 : 60 ≤ m := (le_max_right _ _).trans hm
  have mp : (60 : ℝ) ≤ m := by exact_mod_cast m60
  obtain ⟨all, w, len, att⟩ := best
  have low : lead m ≤ M := by
    obtain ⟨q, hq, a, b⟩ := lower (m := m) (by omega)
    have h := all (List.replicate q false ++ List.replicate (m-q) true) (by simp; omega)
    rw [run_two] at h
    calc lead m ≤ min ((twoRun m q).1 : ℝ) (twoRun m q).2 := le_min a b
      _ = ((min (twoRun m q).1 (twoRun m q).2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ M := by exact_mod_cast h
  refine ⟨low, ?_⟩
  set a := (run w (1,1)).1
  set b := (run w (1,1)).2
  have ha : (M : ℝ) ≤ a := by exact_mod_cast att ▸ min_le_left _ _
  have hb : (M : ℝ) ≤ b := by exact_mod_cast att ▸ min_le_right _ _
  have prod : m * 2^m ≤ 4 * (a * b) := by
    have l := lead_pos m
    have s : (m : ℝ)/2 * 2^m / 2 ≤ lead m * lead m := by
      rw [← two_centre (by omega), lead, ← rpow_add (by norm_num), ← rpow_sub_one (by norm_num)]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := off_half m
      linarith
    have t : lead m * lead m ≤ a * b :=
      mul_le_mul (low.trans ha) (low.trans hb) l.le (Nat.cast_nonneg _)
    have : (m : ℝ) * 2^m ≤ 4 * (a * b) := by linarith
    exact_mod_cast this
  obtain ⟨q, big, hq, h⟩ := two_runs large w len prod
  have sl := slack_le (m := m) (by omega)
  have sn := slack_nonneg m
  have l1 : log m / m ≤ 1 := by
    rw [div_le_one (by linarith)]
    have := log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith)
    linarith
  have l0 : 0 ≤ log m / m := div_nonneg (log_nonneg (by linarith)) (by linarith)
  have factor : (1 + slack m) * (1 + 6 * (log m / m)) ≤ 1 + 1686 * (log m / m) := by
    have : (1 + slack m) * (1 + 6 * (log m / m)) ≤
        (1 + 240 * (log m / m)) * (1 + 6 * (log m / m)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have finish {t : ℝ} (h1 : (M : ℝ) ≤ (1 + slack m) * t)
      (h2 : t ≤ (1 + 6 * (log m / m)) * lead m) : (M : ℝ) ≤ (1 + 1686 * (log m / m)) * lead m := by
    calc (M : ℝ) ≤ (1 + slack m) * ((1 + 6 * (log m / m)) * lead m) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
      _ = ((1 + slack m) * (1 + 6 * (log m / m))) * lead m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right factor (lead_pos m).le
  rcases h with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases upper m60 big hq with u | u
  · exact finish (ha.trans x) u
  · exact finish (hb.trans y) u
  · exact finish (hb.trans x) u
  · exact finish (ha.trans y) u

/-- The quotient by `sqrt (m 2^m)`. -/
theorem lead_eq {m : ℕ} (pos : 0 < m) :
    lead m = √((m : ℝ)/2 * 2^m) * 2 ^ (-off m) := by
  rw [lead, sub_eq_add_neg, rpow_add (by norm_num)]
  congr 1
  rw [← two_centre pos, two_mul, rpow_add (by norm_num), sqrt_mul_self (by positivity)]

theorem off_even {j : ℕ} (pos : 1 ≤ j) : off (2^(2*j)) = 1/2 := by
  have e : centre (2^(2*j)) = ((2^(2*j-1) + j - 1 : ℕ) : ℝ) + 1/2 := by
    have l : logb 2 (((2^(2*j) : ℕ) : ℝ)/2) = 2*j - 1 := by
      push_cast
      rw [logb_div (by positivity) (by norm_num), logb_pow, logb_self_eq_one (by norm_num)]
      push_cast; ring
    have p : (2 : ℝ)^(2*j) = 2 * 2^(2*j-1) := by
      rw [← pow_succ']; congr 1; omega
    have q := Nat.one_le_two_pow (n := 2*j-1)
    rw [centre, l, Nat.cast_sub (by omega)]
    push_cast
    rw [p]; ring
  have low (n : ℤ) : (1 : ℝ)/2 ≤ |centre (2^(2*j)) - n| := by
    rw [e, le_abs]
    rcases le_or_gt n ((2^(2*j-1) + j - 1 : ℕ) : ℤ) with h | h
    · left
      have : (n : ℝ) ≤ ((2^(2*j-1) + j - 1 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · right
      have : ((2^(2*j-1) + j - 1 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
  exact le_antisymm (off_half _) (low _)

theorem off_odd (j : ℕ) : off (2^(2*j+1)) = 0 := by
  have e : centre (2^(2*j+1)) = ((2^(2*j) + j : ℕ) : ℝ) := by
    have l : logb 2 (((2^(2*j+1) : ℕ) : ℝ)/2) = 2*j := by
      push_cast
      rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num), logb_pow,
        logb_self_eq_one (by norm_num)]
      push_cast; ring
    rw [centre, l]
    push_cast
    rw [pow_succ]; ring
  have := off_le (2^(2*j+1)) (2^(2*j) + j)
  rw [e, sub_self, abs_zero] at this
  exact le_antisymm this (abs_nonneg _)

end SignProjection.Quota
