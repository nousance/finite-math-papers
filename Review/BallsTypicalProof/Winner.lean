module

public import Review.BallsTypicalProof.Fibers

@[expose] public section

/-! # One fiber carries almost the whole ball -/

noncomputable section
namespace BallsTypical
open Finset Filter Topology BallsGumbel
open scoped Classical

/-- The arithmetic of the winner. -/
lemma winner {ι : Type} [Fintype ι] {S F : ι → ℝ} {B C ε err : ℝ} (C0 : 0 < C) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4)
    (hF : ∀ I, |F I / (C * Real.exp (S I)) - 1| ≤ ε) (hB : |B - ∑ I, F I| ≤ err) (he : ∀ I, err ≤ ε * (C * Real.exp (S I)))
    {K J : ι} (hJ : J ≠ K) (low : ∀ I, I ≠ K → S I ≤ S J) (gap : 2 * Real.log (8 * Fintype.card ι) ≤ S K - S J) (big : 1 / (Fintype.card ι : ℝ) ≤ ε) :
    (∀ I, I ≠ K → S I < S K ∧ F I < F K) ∧ |B / (C * Real.exp (S K)) - 1| ≤ 2 * ε ∧ 0 < B - F K ∧ 0 < F K ∧
      |Real.log (F K / (B - F K)) - (S K - S J)| ≤ Real.log (8 * Fintype.card ι) := by
  have cN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨K⟩
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have N1 : 1 ≤ N := by rw [hN]; exact_mod_cast cN
  set E : ι → ℝ := fun I => C * Real.exp (S I) with hE
  have E0 : ∀ I, 0 < E I := fun I => mul_pos C0 (Real.exp_pos _)
  have bd : ∀ I, (1 - ε) * E I ≤ F I ∧ F I ≤ (1 + ε) * E I := fun I => by
    have := abs_le.1 (hF I)
    have a : F I / E I ≤ 1 + ε := by linarith [this.2]
    have b : 1 - ε ≤ F I / E I := by linarith [this.1]
    exact ⟨(le_div_iff₀ (E0 I)).1 b, (div_le_iff₀ (E0 I)).1 a⟩
  have mono : ∀ I, I ≠ K → E I ≤ E J := fun I hI => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (low I hI)) C0.le
  have split := add_sum_erase univ F (mem_univ K)
  have up : ∑ I ∈ univ.erase K, F I ≤ (N - 1) * ((1 + ε) * E J) := by
    refine (sum_le_card_nsmul _ _ ((1 + ε) * E J) fun I hI => (bd I).2.trans (mul_le_mul_of_nonneg_left (mono I (mem_erase.1 hI).1) (by linarith))).trans (le_of_eq ?_)
    rw [card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_sub cN, Nat.cast_one]
  have lo : (1 - ε) * E J ≤ ∑ I ∈ univ.erase K, F I :=
    (bd J).1.trans (single_le_sum (fun I _ => le_trans (mul_nonneg (by linarith) (E0 I).le) (bd I).1) (mem_erase.2 ⟨hJ, mem_univ _⟩))
  have hB' := abs_le.1 hB
  have eJ := he J
  have EJ := E0 J
  have eEJ : ε * E J ≤ 1 / 4 * E J := mul_le_mul_of_nonneg_right e1 EJ.le
  have R0 : 1 / 2 * E J ≤ B - F K := by linarith [hB'.1]
  have R1 : B - F K ≤ 2 * N * E J := by
    have : (N - 1) * ((1 + ε) * E J) ≤ (N - 1) * (2 * E J) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [hB'.2]
  have x0 : 0 < 8 * N := by linarith
  have ratio : E K = Real.exp (S K - S J) * E J := by
    simp only [hE]; rw [show S K = (S K - S J) + S J by ring, Real.exp_add]; ring_nf
  have g1 : (8 * N) ^ 2 ≤ Real.exp (S K - S J) := by
    refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 gap)
    rw [two_mul, Real.exp_add, Real.exp_log x0]; ring
  have EK : (8 * N) ^ 2 * E J ≤ E K := by rw [ratio]; exact mul_le_mul_of_nonneg_right g1 EJ.le
  have Rp : 0 < B - F K := lt_of_lt_of_le (by linarith) R0
  have eEK : ε * E K ≤ 1 / 4 * E K := mul_le_mul_of_nonneg_right e1 (E0 K).le
  have Fp : 0 < F K := lt_of_lt_of_le (mul_pos (by linarith) (E0 K)) (bd K).1
  have N2 : 1 ≤ N ^ 2 := one_le_pow₀ N1
  have E64 : 64 * E J ≤ E K := by nlinarith
  refine ⟨fun I hI => ⟨?_, ?_⟩, ?_, Rp, Fp, ?_⟩
  · have : 0 < Real.log (8 * N) := Real.log_pos (by linarith)
    linarith [low I hI]
  · have a := (bd I).2
    have b := (bd K).1
    have c := mono I hI
    have d : (1 + ε) * E I ≤ 2 * E J := mul_le_mul (by linarith) c (E0 I).le (by norm_num)
    linarith
  · have a : |B - E K| ≤ 2 * ε * E K := by
      have t : 2 * N * E J ≤ ε * E K := by
        have : 1 ≤ ε * N := by rwa [div_le_iff₀ (by linarith)] at big
        have h1 : ε * ((8 * N) ^ 2 * E J) ≤ ε * E K := mul_le_mul_of_nonneg_left EK e0.le
        have h2 : 1 * (N * E J) ≤ ε * N * (N * E J) := mul_le_mul_of_nonneg_right this (by positivity)
        nlinarith [mul_pos (show 0 < N by linarith) EJ]
      rw [abs_le]; constructor
      · linarith [(bd K).1]
      · linarith [(bd K).2]
    have : B / E K - 1 = (B - E K) / E K := by have := (E0 K).ne'; field_simp
    change |B / E K - 1| ≤ _
    rw [this, abs_div, abs_of_pos (E0 K), div_le_iff₀ (E0 K)]; exact a
  · have up' : F K / (B - F K) ≤ 8 * N * Real.exp (S K - S J) := by
      rw [div_le_iff₀ Rp]
      have : 4 * E K ≤ 8 * N * Real.exp (S K - S J) * (B - F K) := by
        rw [ratio]
        have h1 : 8 * N * Real.exp (S K - S J) * (1 / 2 * E J) ≤ 8 * N * Real.exp (S K - S J) * (B - F K) := mul_le_mul_of_nonneg_left R0 (by positivity)
        have h2 : 1 * (Real.exp (S K - S J) * E J) ≤ N * (Real.exp (S K - S J) * E J) := mul_le_mul_of_nonneg_right N1 (by positivity)
        linarith
      linarith [(bd K).2, E0 K]
    have lo' : Real.exp (S K - S J) / (8 * N) ≤ F K / (B - F K) := by
      rw [div_le_div_iff₀ x0 Rp]
      have h1 : Real.exp (S K - S J) * (B - F K) ≤ Real.exp (S K - S J) * (2 * N * E J) := mul_le_mul_of_nonneg_left R1 (Real.exp_pos _).le
      have h2 : Real.exp (S K - S J) * (2 * N * E J) = 2 * N * E K := by rw [ratio]; ring
      have h3 : 1 / 2 * E K * (8 * N) ≤ F K * (8 * N) := mul_le_mul_of_nonneg_right (by linarith [(bd K).1]) x0.le
      have : 0 ≤ N * E K := by have := E0 K; positivity
      linarith
    have q : 0 < F K / (B - F K) := div_pos Fp Rp
    have l1 := Real.log_le_log q up'
    have l2 := Real.log_le_log (by positivity) lo'
    rw [Real.log_mul x0.ne' (Real.exp_pos _).ne', Real.log_exp] at l1
    rw [Real.log_div (Real.exp_pos _).ne' x0.ne', Real.log_exp] at l2
    rw [abs_le]; constructor <;> linarith

variable {η : ℝ} {h : ℕ}

def flog (h : ℕ) (t : ℕ) : ℝ := Real.log (h.choose t)

/-- The scale a_n. -/
def an (h : ℕ) (a : ℕ × ℕ) : ℝ := BallsNormal.tau h (a.2 / a.1) (flog h) * Real.sqrt a.1 / scale (number univ h a.1)

/-- log N is negligible against a_n. -/
lemma small_log (hη : 0 < η) (h2 : 2 ≤ h) :
    Tendsto (fun a : ℕ × ℕ => 2 * Real.log (8 * number univ h a.1) / an h a) (reg η) (𝓝 0) ∧ ∀ᶠ a in reg η, 0 < an h a := by
  have h0 : 0 < h := by omega
  have hs : (univ : Finset Bool).Nonempty := univ_nonempty
  obtain ⟨c, c0, hc⟩ := tau_ge hη (nonaffine_log h2)
  have r := (((rad_small (h := h) (sides := univ) h0 hs (s := 1 / 6) (by norm_num)).pow 3).const_mul (4 / c)).comp (reg_fst (η := η))
  rw [zero_pow (by norm_num), mul_zero] at r
  have b0 := (reg_fst (η := η)).eventually ((scale_top (number_top (h := h) (sides := univ) h0 hs)).eventually_gt_atTop 0)
  have r0 := (reg_fst (η := η)).eventually ((rad_top (number_top (h := h) (sides := univ) h0 hs)).eventually_ge_atTop (max 1 (2 * Real.log 8)))
  have N1 := (reg_fst (η := η)).eventually ((number_top (h := h) (sides := univ) h0 hs).eventually_gt_atTop 1)
  have s0 := (reg_fst (η := η)).eventually ((shift_top.comp (rad_top (number_top (h := h) (sides := univ) h0 hs))).eventually_const_lt (show (-1 : ℝ) < 0 by norm_num))
  have pos : ∀ᶠ a in reg η, 0 < an h a := by
    filter_upwards [facts hη, b0] with a fa b0
    obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
    have n0r : (0 : ℝ) < a.1 := by exact_mod_cast n0
    have t := lt_of_lt_of_le c0 (hc _ p0 p1)
    exact div_pos (mul_pos t (Real.sqrt_pos.2 n0r)) b0
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_, pos⟩
  · filter_upwards [pos, N1] with a ha hN
    have : 0 ≤ Real.log (8 * number univ h a.1) := Real.log_nonneg (by linarith)
    positivity
  · filter_upwards [facts hη, b0, r0, N1, s0] with a fa b0 r0 N1 s0
    obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
    have n0r : (0 : ℝ) < a.1 := by exact_mod_cast n0
    have t := hc _ p0 p1
    set R := rad (number univ h a.1) with hR
    have R1 : 1 ≤ R := (le_max_left _ _).trans r0
    have R2 : 2 * Real.log 8 ≤ R := (le_max_right _ _).trans r0
    have L := Real.log_pos N1
    have sq : R ^ 2 = 2 * Real.log (number univ h a.1) := Real.sq_sqrt (by positivity)
    have lg : 2 * Real.log (8 * number univ h a.1) ≤ 2 * R ^ 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]; nlinarith
    have b1 : scale (number univ h a.1) ≤ 2 * R := by
      rw [scale_eq N1]
      have : -1 < shift R := s0
      linarith
    have sn : 0 < Real.sqrt a.1 := Real.sqrt_pos.2 n0r
    have pw : ((a.1 : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt a.1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0r.le, Real.sqrt_eq_rpow]; norm_num
    have tt : 0 < BallsNormal.tau h (a.2 / a.1) (flog h) := lt_of_lt_of_le c0 t
    unfold an
    rw [div_div_eq_mul_div, Function.comp_apply, div_pow, pw]
    calc _ ≤ 2 * R ^ 2 * (2 * R) / (c * Real.sqrt a.1) := by
          have : 0 ≤ 2 * Real.log (8 * number univ h a.1) := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
          have t : c ≤ BallsNormal.tau h (a.2 / a.1) (flog h) := t
          gcongr
      _ = _ := by field_simp; ring

/-- A gap above a vanishing threshold has probability tending to one. -/
lemma gap_whp (hη : 0 < η) (h2 : 2 ≤ h) {θ : ℕ × ℕ → ℝ} (hθ : Tendsto θ (reg η) (𝓝 0)) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ¬ θ a < tops univ h (flog h) 0 a X - tops univ h (flog h) 1 a X) (reg η) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have c : Tendsto (fun y : ℝ => Real.exp (-y)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun y : ℝ => Real.exp (-y) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  obtain ⟨y, y1, y0⟩ := ((c.eventually_const_lt (show 1 - ε < 1 by linarith)).and self_mem_nhdsWithin).exists
  have y0 : 0 < y := y0
  have g := (gumbel_two (sides := univ) (by omega : 0 < h) univ_nonempty hη (nonaffine_log h2) y0.le).eventually_const_lt y1
  filter_upwards [g, hθ.eventually_lt_const y0, facts hη] with a g ha fa
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prb_nonneg _ _), prb_compl fa.2.2.2.2.2.2.2]
  have : prb (tab a) (fun X => y < tops univ h (flog h) 0 a X - tops univ h (flog h) 1 a X) ≤ prb (tab a) fun X => θ a < tops univ h (flog h) 0 a X - tops univ h (flog h) 1 a X :=
    prb_mono fun X _ q => ha.trans q
  have g : 1 - ε < prb (tab a) fun X => y < tops univ h (flog h) 0 a X - tops univ h (flog h) 1 a X := g
  linarith

/-- The error of the ball count is small against every fiber. -/
lemma err_small (h2 : 2 ≤ h) {c ε : ℝ} (hη : 0 < η) (c0 : 0 < c) (hε : 0 < ε) : ∀ᶠ a : ℕ × ℕ in reg η, 0 < factorC h a ∧ Real.exp (-(c * a.1)) ≤ ε * factorC h a := by
  have e1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (h - 1)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop c0)
  have e2 := (e1.const_mul ((2 * Real.pi / c) ^ (h - 1))).comp (reg_fst (η := η))
  rw [mul_zero] at e2
  filter_upwards [e2.eventually_lt_const hε, facts hη] with a e fa
  obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
  have n1 : (1 : ℝ) ≤ a.1 := by exact_mod_cast n0
  have pp := Real.pi_pos
  set p : ℝ := (a.2 : ℝ) / a.1
  have s0 : 0 < p * (1 - p) := mul_pos q0 (by linarith)
  have s1 : p * (1 - p) ≤ 1 := by nlinarith
  have hh : (1 : ℝ) ≤ Real.sqrt h := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ h))
  have pi1 : 1 ≤ 2 * Real.pi * a.1 := by nlinarith [Real.two_le_pi]
  have root : Real.sqrt (2 * Real.pi * (a.1 * (p * (1 - p)))) ≤ 2 * Real.pi * a.1 := by
    refine (Real.sqrt_le_sqrt (y := 2 * Real.pi * a.1) ?_).trans ?_
    · have : (a.1 : ℝ) * (p * (1 - p)) ≤ a.1 * 1 := mul_le_mul_of_nonneg_left s1 (by linarith)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    · rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have k : 0 < Real.sqrt (2 * Real.pi * (a.1 * (p * (1 - p)))) := by positivity
  have C1 : 1 / (2 * Real.pi * a.1) ^ (h - 1) ≤ factorC h a := by
    change _ ≤ Real.sqrt h / Real.sqrt (2 * Real.pi * (a.1 * (p * (1 - p)))) ^ (h - 1)
    exact div_le_div₀ (by positivity) hh (by positivity) (pow_le_pow_left₀ k.le root _)
  refine ⟨lt_of_lt_of_le (by positivity) C1, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left C1 hε.le)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) e.le
  simp only [Function.comp_apply]
  rw [mul_pow c, ← mul_assoc, ← mul_assoc, div_pow, div_mul_cancel₀ _ (by positivity), ← mul_pow]; ring

end BallsTypical
