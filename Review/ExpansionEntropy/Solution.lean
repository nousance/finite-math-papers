module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Decay after summing over the two sets of chosen labels

Use the binomial theorem with weight 1/16 for both choices. Combining
their growth with the trial weight gives an exponential saving of
3/32 before the fixed polynomial factors.
-/

namespace FiniteMath.Review.ExpansionIndex.Entropy

open Finset Filter

private lemma choose_weighted (m j : ℕ) (hj : j ≤ m) :
    (m.choose j : ℝ) ≤ (17 / 16 : ℝ) ^ m * 16 ^ j := by
  have h : (1 / 16 : ℝ) ^ j * 1 ^ (m - j) * (m.choose j : ℝ) ≤ (1 / 16 + 1 : ℝ) ^ m := by
    rw [add_pow]
    exact single_le_sum
      (f := fun i => (1 / 16 : ℝ) ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [one_pow, mul_one, show (1 / 16 + 1 : ℝ) = 17 / 16 by norm_num,
    one_div, inv_pow, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ (by positivity)).mp h

private lemma weighted_trial (m l j : ℕ) (hml : m ≤ l) (hl : l ≤ m + 1) (hj : j ≤ m)
    (c : ℝ) (hc : c ≤ 1 / 64) (hcut : (j : ℝ) ≤ (m : ℝ) / 1024) :
    Real.exp (c * m) *
        ((m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * (3 / 4) ^ (m - j)) ≤
      2 * Real.exp (-(3 / 32 : ℝ) * m) := by
  have hl' : (l.choose j : ℝ) ≤ (17 / 16 : ℝ) ^ (m + 1) * 16 ^ j :=
    (choose_weighted l j (hj.trans hml)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
  have hsub : (3 / 4 : ℝ) ^ (m - j) = (3 / 4 : ℝ) ^ m * (4 / 3 : ℝ) ^ j := by
    have hpow : (3 / 4 : ℝ) ^ m = (3 / 4 : ℝ) ^ (m - j) * (3 / 4 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hpow, mul_assoc, ← mul_pow]
    norm_num
  -- Charge the two binomial factors and the trial cost separately to m and j.
  have hA : (17 / 16 : ℝ) ^ 2 * (3 / 4) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have hB : (16 : ℝ) * 16 * 16 * (4 / 3) ≤ Real.exp 16 := by
    calc
      _ ≤ (2 : ℝ) ^ 16 := by norm_num
      _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have hterm : (m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * (3 / 4) ^ (m - j) ≤
      2 * (Real.exp (-(1 / 8 : ℝ))) ^ m * Real.exp 16 ^ j := by
    calc
      _ ≤ ((17 / 16 : ℝ) ^ m * 16 ^ j) * ((17 / 16 : ℝ) ^ (m + 1) * 16 ^ j) *
          16 ^ j * (3 / 4) ^ (m - j) := by
        gcongr
        exact choose_weighted m j hj
      _ = 17 / 16 * ((17 / 16 : ℝ) ^ 2 * (3 / 4)) ^ m *
          (16 * 16 * 16 * (4 / 3 : ℝ)) ^ j := by
        rw [hsub, pow_succ]
        simp only [sq, mul_pow]
        ring
      _ ≤ _ := by gcongr; norm_num
  calc
    _ ≤ Real.exp (c * m) * (2 * Real.exp (-(1 / 8 : ℝ)) ^ m * Real.exp 16 ^ j) :=
      mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
    _ = 2 * Real.exp (c * m + m * (-(1 / 8 : ℝ)) + j * 16) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      linarith only [hcut, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]

private lemma eventually_polynomial (D : ℝ) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, D * ((m : ℝ) + 1) ^ a * Real.exp (-(3 / 32 : ℝ) * m) ≤
      (1 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ) * m) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop a (by norm_num : (0 : ℝ) < 1 / 32)).const_mul_left
    (|D| * 2 ^ a)).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1] with m hm h1
  change ‖|D| * 2 ^ a * (m : ℝ) ^ a‖ ≤ 1 / 2 * ‖Real.exp ((1 / 32 : ℝ) * m)‖ at hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm
  have h1' : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hpoly : D * ((m : ℝ) + 1) ^ a ≤ 1 / 2 * Real.exp ((1 / 32 : ℝ) * m) := by
    calc
      _ ≤ |D| * (2 * (m : ℝ)) ^ a := mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (by linarith only [h1']) _) (by positivity) (abs_nonneg _)
      _ = |D| * 2 ^ a * (m : ℝ) ^ a := by rw [mul_pow, mul_assoc]
      _ ≤ _ := hm
  apply (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A uniform finite estimate for the entire sum, keeping the floor
and the prefactors used in the trial count. -/
theorem trial_cost_le (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hc₁ : c ≤ 1 / 64) (hc₂ : c ≤ δ / 1024)
    (m l : ℕ) (hml : m ≤ l) (hl : l ≤ m + 1) :
    (((⌊c * m / Real.log (3 / 2)⌋₊ + 1 : ℕ) : ℝ) * (16 * Real.exp (c * m))) *
      (∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) * δ ≤ c * m),
        (m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * ((2 * m ^ 2 : ℕ) : ℝ) *
          (3 / 2) * (3 / 4) ^ (m - j)) ≤
    96 * ((m : ℝ) + 1) ^ 4 * Real.exp (-(3 / 32 : ℝ) * m) := by
  let S := (Finset.range (m + 1)).filter (fun j : ℕ => (j : ℝ) * δ ≤ c * m)
  let f (j : ℕ) := (m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * ((2 * m ^ 2 : ℕ) : ℝ) *
    (3 / 2) * (3 / 4) ^ (m - j)
  have hterm (j : ℕ) (hj : j ∈ S) :
      Real.exp (c * m) * f j ≤ 6 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(3 / 32 : ℝ) * m) := by
    obtain ⟨hmem, hcut⟩ := Finset.mem_filter.mp hj
    have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
    have hj' : (j : ℝ) ≤ (m : ℝ) / 1024 := by
      apply le_of_mul_le_mul_right _ hδ
      linarith only [hcut, mul_le_mul_of_nonneg_right hc₂ (Nat.cast_nonneg (α := ℝ) m)]
    have hb := weighted_trial m l j hml hl hjm c hc₁ hj'
    have hm' : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by gcongr; linarith
    calc
      _ = (Real.exp (c * m) *
        ((m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * (3 / 4) ^ (m - j))) *
          (3 * (m : ℝ) ^ 2) := by unfold f; push_cast; ring
      _ ≤ (2 * Real.exp (-(3 / 32 : ℝ) * m)) * (3 * ((m : ℝ) + 1) ^ 2) := by gcongr
      _ = _ := by ring
  have hcard : (S.card : ℝ) ≤ (m : ℝ) + 1 := by
    have h : S.card ≤ m + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact_mod_cast h
  have hsum : (∑ j ∈ S, Real.exp (c * m) * f j) ≤
      ((m : ℝ) + 1) * (6 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(3 / 32 : ℝ) * m)) := by
    have h := Finset.sum_le_card_nsmul S _ _ hterm
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hlog : 1 / 64 ≤ Real.log (3 / 2) := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hfloor : ((⌊c * m / Real.log (3 / 2)⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    have hlog' : 0 < Real.log (3 / 2) := hc.trans_le (hc₁.trans hlog)
    rw [Nat.cast_add, Nat.cast_one]
    apply add_le_add_left
    refine (Nat.floor_le (by positivity)).trans ((div_le_iff₀ hlog').mpr ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hc₁.trans hlog) (Nat.cast_nonneg _)
  calc
    _ = (((⌊c * m / Real.log (3 / 2)⌋₊ + 1 : ℕ) : ℝ) * 16) *
        (∑ j ∈ S, Real.exp (c * m) * f j) := by
      rw [← Finset.mul_sum]
      unfold S f
      ring
    _ ≤ (((m : ℝ) + 1) * 16) *
        (((m : ℝ) + 1) * (6 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(3 / 32 : ℝ) * m))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hfloor (by norm_num)) hsum
        (sum_nonneg fun j _ => by unfold f; positivity) (by positivity)
    _ = _ := by ring

private lemma positive_rate (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1 / 2) :
    0 < -Real.log (1 - β / 4) :=
  neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

/-- The polynomially weighted sparse error takes at most half of
the claimed exponential bound, uniformly over the longer dimension. -/
theorem eventually_sparse_cost_le (D : ℝ) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l →
      D * ((m : ℝ) + 1) ^ a * (3 / 5 : ℝ) ^ l ≤
      (1 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ) * m) := by
  filter_upwards [eventually_polynomial |D| a] with m hm
  intro l hml
  have hbase : (3 / 5 : ℝ) ^ l ≤ Real.exp (-(3 / 32 : ℝ) * m) := by
    calc
      _ ≤ (3 / 5 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hml
      _ ≤ (Real.exp (-(3 / 32 : ℝ))) ^ m :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (-(3 / 32 : ℝ))]) _
      _ = _ := by rw [← Real.exp_natCast_mul, mul_comm]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
    hbase (by positivity) (by positivity)).trans hm

/-- The full trial count and a fixed polynomial times the cost of the
sparse exceptional event have a common exponential bound. -/
theorem eventually_trial_cost_add_le (β c : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1 / 2)
    (hc : 0 < c) (hc₁ : c ≤ 1 / 64) (hc₂ : c ≤ -Real.log (1 - β / 4) / 1024) (D : ℝ) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m + 1 →
      (((⌊c * m / Real.log (3 / 2)⌋₊ + 1 : ℕ) : ℝ) * (16 * Real.exp (c * m))) *
        (∑ j ∈ (Finset.range (m + 1)).filter
            (fun j : ℕ => (j : ℝ) * (-Real.log (1 - β / 4)) ≤ c * m),
          (m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * ((2 * m ^ 2 : ℕ) : ℝ) *
            (3 / 2) * (3 / 4) ^ (m - j)) +
        D * ((m : ℝ) + 1) ^ a * (3 / 5 : ℝ) ^ l ≤
      Real.exp (-(1 / 16 : ℝ) * m) := by
  filter_upwards [eventually_polynomial 96 4, eventually_sparse_cost_le D a] with m htrial hsparse
  intro l hml hl
  have h := trial_cost_le _ c (positive_rate β hβ hβ') hc hc₁ hc₂ m l hml hl
  refine (add_le_add (h.trans htrial) (hsparse l hml)).trans_eq ?_
  ring

/-- Explicit small choices of c give the exponential trial bound. -/
theorem eventually_trial_cost_le (β c : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1 / 2)
    (hc : 0 < c) (hc₁ : c ≤ 1 / 64) (hc₂ : c ≤ -Real.log (1 - β / 4) / 1024) :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m + 1 →
      (((⌊c * m / Real.log (3 / 2)⌋₊ + 1 : ℕ) : ℝ) * (16 * Real.exp (c * m))) *
        (∑ j ∈ (Finset.range (m + 1)).filter
            (fun j : ℕ => (j : ℝ) * (-Real.log (1 - β / 4)) ≤ c * m),
          (m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * ((2 * m ^ 2 : ℕ) : ℝ) *
            (3 / 2) * (3 / 4) ^ (m - j)) ≤
      Real.exp (-(1 / 16 : ℝ) * m) := by
  simpa only [zero_mul, add_zero] using
    eventually_trial_cost_add_le β c hβ hβ' hc hc₁ hc₂ 0 0

/-- Both exponents can be fixed before the matrix dimensions are chosen. -/
theorem exists_trial_decay (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1 / 2) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m + 1 →
        (((⌊c * m / Real.log (3 / 2)⌋₊ + 1 : ℕ) : ℝ) * (16 * Real.exp (c * m))) *
          (∑ j ∈ (Finset.range (m + 1)).filter
              (fun j : ℕ => (j : ℝ) * (-Real.log (1 - β / 4)) ≤ c * m),
            (m.choose j : ℝ) * (l.choose j : ℝ) * 16 ^ j * ((2 * m ^ 2 : ℕ) : ℝ) *
              (3 / 2) * (3 / 4) ^ (m - j)) ≤
        Real.exp (-c' * m) := by
  have hδ := positive_rate β hβ hβ'
  let c := min (1 / 64 : ℝ) (-Real.log (1 - β / 4) / 1024)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  exact ⟨c, 1 / 16, hc, by norm_num,
    eventually_trial_cost_le β c hβ hβ' hc (min_le_left _ _) (min_le_right _ _)⟩

#print axioms trial_cost_le
#print axioms eventually_sparse_cost_le
#print axioms eventually_trial_cost_add_le
#print axioms eventually_trial_cost_le
#print axioms exists_trial_decay

end FiniteMath.Review.ExpansionIndex.Entropy
