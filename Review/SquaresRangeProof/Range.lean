module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The sign of 3 p (1 - p) log 3 - H(p). -/

noncomputable section
namespace SquaresRg
open Set Real

def gap (p : ℝ) : ℝ := 3 * (p * (1 - p)) * log 3 - binEntropy p

lemma ent (p : ℝ) : binEntropy p = -p * log p + -(1 - p) * log (1 - p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; rfl

lemma gap_cont : Continuous gap := by unfold gap; fun_prop

lemma gap_symm (p : ℝ) : gap (1 - p) = gap p := by unfold gap; rw [binEntropy_one_sub]; ring

def d1 (p : ℝ) : ℝ := 3 * (1 - 2 * p) * log 3 - (log (1 - p) - log p)
def d2 (p : ℝ) : ℝ := -6 * log 3 + 1 / (p * (1 - p))

lemma has1 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : HasDerivAt gap (d1 p) p := by
  have a := (((hasDerivAt_id p).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))).const_mul 3).mul_const (log 3)
  have b := hasDerivAt_binEntropy h0.ne' h1.ne
  refine (a.sub b).congr_deriv ?_
  unfold d1; simp only [Pi.mul_apply, Pi.sub_apply, id]; ring

lemma has2 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : HasDerivAt d1 (d2 p) p := by
  have hq : 1 - p ≠ 0 := by linarith
  have a := (((hasDerivAt_const p (1 : ℝ)).sub ((hasDerivAt_id p).const_mul 2)).const_mul 3).mul_const (log 3)
  have b := (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).log hq).sub (hasDerivAt_log h0.ne')
  refine (a.sub b).congr_deriv ?_
  unfold d2
  have := h0.ne'
  simp only [Pi.sub_apply, id]
  field_simp; ring

lemma log3 : 1 < log 3 := by
  rw [lt_log_iff_exp_lt (by norm_num)]; exact exp_one_lt_three

/-- Where the second derivative changes sign. -/
lemma turn : ∃ q : ℝ, 0 < q ∧ q < 1 / 2 ∧ (∀ p, 0 < p → p < q → 0 ≤ d2 p) ∧ ∀ p, q < p → p < 1 / 2 → d2 p ≤ 0 := by
  have h3 := log3
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (6 * log 3) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc4 : c < 1 / 4 := by rw [hc, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs : √(1 - 4 * c) ^ 2 = 1 - 4 * c := sq_sqrt (by linarith)
  have hs0 : 0 < √(1 - 4 * c) := sqrt_pos.2 (by linarith)
  have hs1 : √(1 - 4 * c) < 1 := by rw [sqrt_lt' one_pos]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - 4 * c) := ⟨_, rfl⟩
  rw [← hw] at hs hs0 hs1
  have key : ∀ p, 0 < p → p < 1 → d2 p = (c - p * (1 - p)) / (c * (p * (1 - p))) := by
    intro p h0 h1
    have h2 : 0 < 1 - p := by linarith
    have h4 : 6 * log 3 = 1 / c := by rw [hc]; field_simp
    unfold d2
    rw [show -6 * log 3 = - (6 * log 3) by ring, h4]; field_simp; ring
  refine ⟨(1 - w) / 2, by linarith, by linarith, fun p h0 h1 => ?_, fun p h0 h1 => ?_⟩
  · have h2 : 0 < 1 - p := by linarith
    rw [key p h0 (by linarith)]
    refine div_nonneg ?_ (by positivity)
    nlinarith
  · have h2 : 0 < 1 - p := by linarith
    have hp : 0 < p := by linarith
    rw [key p hp (by linarith)]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith

lemma gap_zero : gap 0 = 0 := by simp [gap]

lemma gap_half : 0 < gap (1 / 2) := by
  unfold gap
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy_two_inv]
  have : 4 * log 2 < 3 * log 3 := by
    rw [show 4 * log 2 = log (2 ^ 4) by rw [log_pow]; norm_num, show 3 * log 3 = log (3 ^ 3) by rw [log_pow]; norm_num]
    exact log_lt_log (by norm_num) (by norm_num)
  norm_num; linarith

lemma gap_sixth : 0 < gap (1 / 6) := by
  unfold gap
  have e : binEntropy (1 / 6) = 1 / 6 * log 6 + 5 / 6 * (log 6 - log 5) := by
    rw [ent, show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num, log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), log_one]; ring
  have h6 : log 6 = log 2 + log 3 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [e, h6]
  have : 12 * log 2 + 7 * log 3 < 10 * log 5 := by
    rw [show 12 * log 2 = log (2 ^ 12) by rw [log_pow]; norm_num, show 7 * log 3 = log (3 ^ 7) by rw [log_pow]; norm_num,
      show 10 * log 5 = log (5 ^ 10) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Positivity passes to larger arguments below one half. -/
lemma up {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (h : 0 < gap x) : 0 < gap y := by
  obtain ⟨q, q0, q1, hv, hc⟩ := turn
  have conv : ConvexOn ℝ (Icc 0 q) gap := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 q) gap_cont.continuousOn (f' := d1) (f'' := d2) ?_ ?_ ?_
    · intro p hp; rw [interior_Icc] at hp ⊢; exact (has1 hp.1 (by linarith [hp.2])).hasDerivWithinAt
    · intro p hp; rw [interior_Icc] at hp ⊢; exact (has2 hp.1 (by linarith [hp.2])).hasDerivWithinAt
    · intro p hp; rw [interior_Icc] at hp; exact hv p hp.1 hp.2
  have conc : ConcaveOn ℝ (Icc q (1 / 2)) gap := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc q (1 / 2)) gap_cont.continuousOn (f' := d1) (f'' := d2) ?_ ?_ ?_
    · intro p hp; rw [interior_Icc] at hp ⊢; exact (has1 (by linarith [hp.1]) (by linarith [hp.2])).hasDerivWithinAt
    · intro p hp; rw [interior_Icc] at hp ⊢; exact (has2 (by linarith [hp.1]) (by linarith [hp.2])).hasDerivWithinAt
    · intro p hp; rw [interior_Icc] at hp; exact hc p hp.1 hp.2
  have hx0 : 0 < x := lt_of_le_of_ne hx fun h' => by rw [← h', gap_zero] at h; exact lt_irrefl _ h
  have low : ∀ y, x ≤ y → y ≤ q → 0 < gap y := by
    intro y hxy hy
    have hy0 : 0 < y := by linarith
    have := conv.2 (left_mem_Icc.2 q0.le) (show y ∈ Icc 0 q from ⟨hy0.le, hy⟩) 
      (show (0 : ℝ) ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy0]; exact hxy) (show 0 ≤ x / y by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, gap_zero] at this
    rw [div_mul_cancel₀ _ hy0.ne'] at this
    have h2 := h.trans_le this
    exact (pos_iff_pos_of_mul_pos h2).1 (by positivity)
  have high : ∀ x, q ≤ x → x ≤ y → 0 < gap x → 0 < gap y := by
    intro x hq hxy h
    have := conc.min_le_of_mem_Icc (show x ∈ Icc q (1 / 2) from ⟨hq, by linarith⟩) (right_mem_Icc.2 q1.le) (show y ∈ Icc x (1 / 2) from ⟨hxy, hy⟩)
    exact (lt_min h gap_half).trans_le this
  by_cases hyq : y ≤ q
  · exact low y hxy hyq
  · push Not at hyq
    by_cases hxq : x ≤ q
    · exact high q le_rfl hyq.le (low q hxq le_rfl)
    · exact high x (by linarith) hxy h

lemma small {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 27) : gap p ≤ 0 := by
  unfold gap
  have h3 := log3
  have e : 3 * log 3 ≤ log p⁻¹ := by
    rw [show 3 * log 3 = log 27 by rw [show (27 : ℝ) = 3 ^ 3 by norm_num, log_pow]; norm_num]
    refine log_le_log (by norm_num) ?_
    rw [show (27 : ℝ) = (1 / 27)⁻¹ by norm_num]; exact inv_anti₀ h0 h1
  have h4 : 0 ≤ (1 - p) * log (1 - p)⁻¹ := mul_nonneg (by linarith) (log_nonneg (by rw [one_le_inv₀ (by linarith)]; linarith))
  have h5 := mul_le_mul_of_nonneg_left e h0.le
  rw [log_inv] at h4 h5
  rw [ent]
  have h6 : 0 ≤ p * p * log 3 := by positivity
  nlinarith

theorem range : ∃ s : ℝ, 0 < s ∧ s < 1 / 6 ∧ ∀ p, 0 < p → p < 1 → (0 < gap p ↔ s < p ∧ p < 1 - s) := by
  let P : Set ℝ := {p | 0 < p ∧ 0 < gap p}
  have hbdd : BddBelow P := ⟨0, fun p hp => hp.1.le⟩
  have hne : (1 / 6 : ℝ) ∈ P := ⟨by norm_num, gap_sixth⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sInf P := ⟨_, rfl⟩
  have hlow : 1 / 27 ≤ s := by
    rw [hs]
    refine le_csInf ⟨_, hne⟩ fun p hp => ?_
    by_contra h
    exact absurd (small hp.1 (not_le.1 h).le) (not_le.2 hp.2)
  have hs0 : 0 < s := by linarith
  have hsle : ∀ p ∈ P, s ≤ p := fun p hp => by rw [hs]; exact csInf_le hbdd hp
  have hnot : ¬ 0 < gap s := by
    intro h
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const gap_cont) s h
    have hm : s - min (ε / 2) (s / 2) ∈ P := by
      have a1 := min_le_left (ε / 2) (s / 2)
      have a2 := min_le_right (ε / 2) (s / 2)
      have a3 : 0 < min (ε / 2) (s / 2) := lt_min (by linarith) (by linarith)
      refine ⟨by linarith, hb ?_⟩
      rw [Metric.mem_ball, dist_eq, abs_lt]; constructor <;> linarith
    have a3 : 0 < min (ε / 2) (s / 2) := lt_min (by linarith) (by linarith)
    have := hsle _ hm; linarith
  have h6 : s < 1 / 6 := lt_of_le_of_ne (hsle _ hne) fun h => hnot (by rw [h]; exact gap_sixth)
  have half : ∀ p, 0 < p → p ≤ 1 / 2 → (0 < gap p ↔ s < p) := by
    intro p h0 h1
    constructor
    · intro h
      exact lt_of_le_of_ne (hsle p ⟨h0, h⟩) fun h' => hnot (h' ▸ h)
    · intro h
      rw [hs] at h
      obtain ⟨x, hx, hxp⟩ := exists_lt_of_csInf_lt ⟨_, hne⟩ h
      exact up hx.1.le hxp.le h1 hx.2
  refine ⟨s, hs0, h6, fun p h0 h1 => ?_⟩
  by_cases hp : p ≤ 1 / 2
  · rw [half p h0 hp]
    exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩
  · push Not at hp
    rw [← gap_symm, half (1 - p) (by linarith) (by linarith)]
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩

theorem positive_min : ∃ x : ℝ, 1 / 6 ≤ x ∧ x ≤ 5 / 6 ∧ 0 < gap x ∧ ∀ p, 1 / 6 ≤ p → p ≤ 5 / 6 → gap x ≤ gap p := by
  obtain ⟨s, _, h6, h⟩ := range
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc (a := (1 / 6 : ℝ)) (b := 5 / 6)).exists_isMinOn ⟨1 / 6, by norm_num, by norm_num⟩ gap_cont.continuousOn
  exact ⟨x, hx.1, hx.2, (h x (by linarith [hx.1]) (by linarith [hx.2])).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun p h1 h2 => hm ⟨h1, h2⟩⟩

lemma gap_eq (p : ℝ) : gap p = 3 * (p * (1 - p)) * log 3 - (-p * log p - (1 - p) * log (1 - p)) := by
  unfold gap; rw [ent]; ring

end SquaresRg
