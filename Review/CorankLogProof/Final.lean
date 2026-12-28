module

public import Review.CorankLogProof.Count

@[expose] public section

/-! # The uniform logarithmic rate, including signs and rectangles -/

noncomputable section
namespace CorankLog
open CorankExtra CorankExtra.Explicit

variable {m n k w : ℕ}

lemma cutoff (hw : 16 ≤ w) (hn : 2^61*(w:ℝ) ≤ Real.logb 2 n) :
    2^(35*(2^55*w+3)+1) ≤ n := by
  apply CorankFast.power_of_log (by positivity)
  have h : 35*(2^55*w+3)+1 ≤ 2^61*w := by omega
  exact le_trans (by exact_mod_cast h : ((35*(2^55*w+3)+1 : ℕ) : ℝ) ≤ 2^61*(w:ℝ)) hn

theorem square_signs (hw : 16 ≤ w) (hn : 2^61*(w:ℝ) ≤ Real.logb 2 n) (hkn : k < n) :
    Corank.signProbability ℝ n k ≤ (2:ℝ)^(-(1 - 7/(w:ℝ))*n*k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hwR0 : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hcut := cutoff hw hn
  rw [pow_succ] at hcut
  have hN : 2^(35*(2^55*w+3)) ≤ n := by omega
  have hwn : w ≤ n := by
    have h1 : w ≤ 2^w := Nat.lt_two_pow_self.le
    exact h1.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hN)
  rw [Corank.sign_law ℝ (by omega)]
  refine (binary hw rfl hN (by omega : k ≤ n)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : (1:ℝ) ≤ 1/w * n := by
    rw [one_div_mul_eq_div, one_le_div hwR0]
    exact_mod_cast hwn
  have h2 : (1 - 7/(w:ℝ))*((n + 1 : ℕ):ℝ) ≤ (1 - 6/(w:ℝ))*n := by
    push_cast
    have h3 : 0 ≤ 1/(w:ℝ) := by positivity
    simp only [div_eq_mul_inv] at h1 h3 ⊢
    linarith
  linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- A linear cutoff in the reciprocal error parameter. -/
theorem all (hw : 16 ≤ w) (hn : 2^61*(w:ℝ) ≤ Real.logb 2 n)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    CorankFast.All m n k (7 / w) := by
  constructor
  · intro h
    have hu := square_signs hw hn (h.trans_le hmn)
    obtain ⟨hl, he, hs⟩ := SignRectangle.sandwich ℝ hk h hmn
    rw [signs_exact h.le, signs_tail h.le]
    exact ⟨within (by omega) hk hl (he.trans (hs.trans hu)), within (by omega) hk
      (hl.trans he) (hs.trans hu)⟩
  · have hcut := cutoff hw hn
    rw [pow_succ] at hcut
    have hb := binary hw rfl (by omega : 2^(35*(2^55*w+3)) ≤ n) (hkm.trans hmn)
    have hl := bits_exact_lower hk hkm hmn
    have he := bits_exact_le m n k
    have hs := (bits_square_upper k hmn).trans ((bits_square n k).trans_le hb)
    have h67 : 6/(w:ℝ) ≤ 7/w := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg w)
    exact ⟨(within (by omega) hk hl (he.trans hs)).mono h67,
      (within (by omega) hk (hl.trans he) hs).mono h67⟩

/-- Rounding w down from (log₂ n)/2^61 costs at most a factor two. -/
theorem log_rate (hn : (2:ℝ)^66 ≤ Real.logb 2 n) (hk : 1 ≤ k)
    (hkm : k ≤ m) (hmn : m ≤ n) :
    CorankFast.All m n k (2^65 / Real.logb 2 n) := by
  let u := Real.logb 2 n
  let w := ⌊u/2^61⌋₊
  have hu : (2:ℝ)^66 ≤ u := hn
  have hu0 : 0 < u := by linarith
  have hw : 16 ≤ w := Nat.le_floor (by push_cast; linarith)
  have hw0 : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have h1 : (w:ℝ) ≤ u/2^61 := Nat.floor_le (by positivity)
  have h2 : u/2^61 < (w:ℝ) + 1 := Nat.lt_floor_add_one _
  refine (all hw (by change 2^61*(w:ℝ) ≤ u; linarith) hk hkm hmn).mono ?_
  change 7/(w:ℝ) ≤ 2^65/u
  rw [div_le_div_iff₀ hw0 hu0]
  linarith

/-- An all-size bound using the trivial loss of one below the numerical cutoff. -/
theorem uniform_order (hn : 2 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    CorankFast.All m n k (2^66 / Real.logb 2 n) := by
  have hu : 0 < Real.logb 2 n := lt_of_lt_of_le zero_lt_one (CorankFast.log_ge_one hn)
  rcases le_or_gt ((2:ℝ)^66) (Real.logb 2 n) with h | h
  · exact (log_rate h hk hkm hmn).mono (div_le_div_of_nonneg_right (by norm_num) hu.le)
  · exact (CorankFast.all_one hk hkm hmn).mono ((one_le_div hu).mpr h.le)

end CorankLog
