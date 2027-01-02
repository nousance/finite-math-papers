module

public import Review.DiagonalRepeatedProof.Build
public import Review.MarginCostProof.Answer
public import Review.DiagonalResponse.Solution

@[expose] public section

/-! # The probability of repeated rows and its increase -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRepeated
open Finset
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open DiagonalLog (fam mem_fam pr_eq)
open MarginCost (width norma)
open scoped Classical

theorem prob_half {M n a c : ℕ} : MarginCost.Answer.prob (1 / 2) (fun _ : Fin M => a) (fun _ : Fin n => c) = cnt M n a c * (1 / 2) ^ (M * n) := by
  unfold MarginCost.Answer.prob cnt
  rw [← sum_filter]
  have : ∀ Y : Fin M → Fin n → Bool, ∏ i, ∏ j, (if Y i j then (1 / 2 : ℝ) else 1 - 1 / 2) = (1 / 2) ^ (M * n) := by
    intro Y
    have : ∀ i j, (if Y i j then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun i j => by split_ifs <;> norm_num
    simp only [this, prod_const, card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  simp only [this, sum_const, nsmul_eq_mul]
  congr 2
  exact congrArg card (filter_congr fun _ _ => Iff.rfl)

/-- The logarithm of the width. -/
def lw (N : ℕ) : ℝ := Real.log (width (1 / 2) N)

theorem width_pos {N : ℕ} (hN : 1 ≤ N) : 0 < width (1 / 2) N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold width; have := Real.pi_pos; apply Real.sqrt_pos.2; positivity

theorem lw_eq {N : ℕ} (hN : 1 ≤ N) : lw N = 1 / 2 * Real.log (Real.pi / 2 * N) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.pi_pos
  rw [lw, width, Real.log_sqrt (by positivity)]
  rw [show 2 * Real.pi * (1 / 2 * (1 - 1 / 2)) * (N : ℝ) = Real.pi / 2 * N by ring]; ring

theorem lw_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ lw N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [lw_eq hN]
  have := Real.log_nonneg (show 1 ≤ Real.pi / 2 * N by nlinarith [Real.pi_gt_three])
  linarith

theorem lw_le {N : ℕ} (hN : 1 ≤ N) : lw N ≤ 2 * Real.sqrt N := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have w := width_pos hN
  have h1 := Real.log_le_sub_one_of_pos w
  have h2 : width (1 / 2) N ≤ 2 * Real.sqrt N := by
    unfold width
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt n0.le]
    nlinarith [Real.pi_lt_four]
  rw [lw]; linarith

/-- The number of regular tables at half density. -/
theorem cnt_rate : ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M n a c : ℕ, M₀ ≤ M → M ≤ n → (a : ℝ) = 1 / 2 * n → (c : ℝ) = 1 / 2 * M →
    0 < cnt M n a c ∧ |Real.log (cnt M n a c) - (M * n * Real.log 2 - n * lw M - M * lw n)| ≤ n := by
  obtain ⟨M₀, h⟩ := MarginCost.Answer.regular_cost (η := 1 / 2) (ε := 1) (by norm_num) one_pos
  refine ⟨max M₀ 1, le_max_right _ _, fun M n a c hM hn ha hc => ?_⟩
  have M1 : 1 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨h1, h2⟩ := h M n ((le_max_left _ _).trans hM) hn (1 / 2) le_rfl (by norm_num) a c ha hc
  rw [MarginCost.Answer.B_eq _ _ _ (by norm_num) (by norm_num), prob_half] at h1 h2
  have wM := width_pos M1
  have wn := width_pos (M1.trans hn)
  have N0 : 0 < norma (1 / 2) M n := by unfold norma; positivity
  have c0 : (0 : ℝ) < cnt M n a c := by
    have : 0 < (cnt M n a c : ℝ) * (1 / 2) ^ (M * n) := lt_of_lt_of_le (by positivity) h1
    exact (mul_pos_iff_of_pos_right (by positivity)).1 this
  refine ⟨by exact_mod_cast c0, ?_⟩
  have l1 := Real.log_le_log (by positivity) h1
  have l2 := Real.log_le_log (by positivity) h2
  have e1 : Real.log (norma (1 / 2) M n) = -(n * lw M) - M * lw n := by
    unfold norma lw
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]; ring
  have e2 : Real.log ((cnt M n a c : ℝ) * (1 / 2) ^ (M * n)) = Real.log (cnt M n a c) - M * n * Real.log 2 := by
    rw [Real.log_mul c0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  rw [e2, Real.log_mul N0.ne' (Real.exp_pos _).ne', Real.log_exp, e1] at l1 l2
  rw [abs_le]; constructor <;> linarith

variable {s q : ℕ}

theorem pr_repeated (hs : 1 ≤ s) : pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s)) =
    ((s + s + (q + q)).choose (s + q) : ℝ) * cnt (q + q) (s + s + (q + q)) (s + q) q / cnt (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) := by
  have := count_all (q := q) hs
  unfold pr
  rw [this]; push_cast; rfl

/-- The size of L. -/
theorem size : ∃ (t₀ : ℕ), ∀ s q : ℕ, t₀ ≤ s → s ≤ q →
    0 < pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s)) ∧
    |-Real.log (pr (s + s + (q + q)) (s + s + (q + q)) (s + q) (s + q) (Repeated (s + s))) -
      (s + s : ℕ) * (s + s + (q + q) : ℕ) * Real.log 2| ≤ 3 * (s + s + (q + q) : ℕ) + 2 * s + 4 * s * Real.sqrt (s + s + (q + q) : ℕ) := by
  obtain ⟨M₀, h1, h⟩ := cnt_rate
  refine ⟨M₀, fun s q hs hq => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = s + s + (q + q) := ⟨_, rfl⟩
  have s1 : 1 ≤ s := h1.trans hs
  have nR : (n : ℝ) = 2 * s + 2 * q := by rw [hn]; push_cast; ring
  obtain ⟨c1, r1⟩ := h (q + q) n (s + q) q (by omega) (by omega) (by rw [nR]; push_cast; ring) (by push_cast; ring)
  obtain ⟨c2, r2⟩ := h n n (s + q) (s + q) (by omega) le_rfl (by rw [nR]; push_cast; ring) (by rw [nR]; push_cast; ring)
  have pe := pr_repeated (q := q) s1
  rw [← hn] at pe ⊢
  have b0 : 0 < n.choose (s + q) := Nat.choose_pos (by omega)
  have b0' : (0 : ℝ) < n.choose (s + q) := by exact_mod_cast b0
  have c1' : (0 : ℝ) < cnt (q + q) n (s + q) q := by exact_mod_cast c1
  have c2' : (0 : ℝ) < cnt n n (s + q) (s + q) := by exact_mod_cast c2
  have s0 : (0 : ℝ) < s := by exact_mod_cast s1
  have sq : (s : ℝ) ≤ q := by exact_mod_cast hq
  have n0 : (0 : ℝ) < n := by linarith
  refine ⟨by rw [pe]; positivity, ?_⟩
  rw [pe, Real.log_div (by positivity) c2'.ne', Real.log_mul b0'.ne' c1'.ne']
  have lb0 : 0 ≤ Real.log (n.choose (s + q)) := Real.log_nonneg (by exact_mod_cast b0)
  have lb1 : Real.log (n.choose (s + q)) ≤ n := by
    rw [Real.log_le_iff_le_exp b0']
    have h1 : ((n.choose (s + q) : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n _
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc _ ≤ (2 : ℝ) ^ n := h1
      _ ≤ Real.exp 1 ^ n := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have dw : 0 ≤ lw n - lw (q + q) ∧ n * (lw n - lw (q + q)) ≤ 2 * s := by
    have qq : (0 : ℝ) < ((q + q : ℕ) : ℝ) := by push_cast; linarith
    have e : lw n - lw (q + q) = 1 / 2 * Real.log (n / (q + q : ℕ)) := by
      rw [lw_eq (by omega), lw_eq (by omega), Real.log_div n0.ne' qq.ne', Real.log_mul (by positivity) n0.ne', Real.log_mul (by positivity) qq.ne']; ring
    have x1 : 1 ≤ (n : ℝ) / (q + q : ℕ) := by rw [le_div_iff₀ qq]; push_cast; linarith
    have x2 := Real.log_nonneg x1
    have x3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (q + q : ℕ) by positivity)
    refine ⟨by rw [e]; linarith, ?_⟩
    rw [e]
    have x4 : (n : ℝ) / (q + q : ℕ) - 1 = s / q := by
      have : (q : ℝ) ≠ 0 := by linarith
      rw [nR]; push_cast; field_simp; ring
    rw [x4] at x3
    calc (n : ℝ) * (1 / 2 * Real.log (n / (q + q : ℕ))) ≤ n * (1 / 2 * (s / q)) := by gcongr
      _ ≤ (4 * q) * (1 / 2 * (s / q)) := by gcongr; linarith
      _ = _ := by have : (q : ℝ) ≠ 0 := by linarith
                  field_simp; norm_num
  have w0 := lw_nonneg (N := n) (by omega)
  have w1 := lw_le (N := n) (by omega)
  have w2 : (s : ℝ) * lw n ≤ s * (2 * Real.sqrt n) := by gcongr
  have w3 : 0 ≤ (s : ℝ) * lw n := by positivity
  have w4 : 0 ≤ (n : ℝ) * (lw n - lw (q + q)) := mul_nonneg n0.le dw.1
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have eq1 : ((q + q : ℕ) : ℝ) = n - 2 * s := by rw [nR]; push_cast; ring
  have eq2 : ((s + s : ℕ) : ℝ) = 2 * s := by push_cast; ring
  rw [eq1] at r1'
  rw [eq2, abs_le]
  constructor <;> nlinarith [r1'.1, r1'.2, r2'.1, r2'.2, dw.2]

end DiagonalRepeated
