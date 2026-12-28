module

public import Review.NearFair.Analytic.Main
public import Review.NearFair.Rectangular
public import Review.NearFair.Dyadic
public import Review.NearFair.Exponential
public import Review.NearFair.Box
public import Review.NearFair.Threshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Near-fair incompressible kernels with a bounded row deficit

This assembles the proved lattice count with rounding, tensorization,
permutations and a uniform spectral estimate. The lattice constant and
bias window are chosen before the number of missing rows and before the
desired exponential saving.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Tikhomirov.TheoremA

noncomputable section

theorem exists_mul_exp_neg_le {B t : ℝ} (ht : 0 < t) :
    ∃ S : ℝ, 1 ≤ S ∧ B * Real.exp (-S) ≤ t := by
  obtain ⟨S, hS, h⟩ := exists_exp_ge (B / t)
  refine ⟨S, hS, ?_⟩
  have hb : B ≤ t * Real.exp S := by
    simpa only [mul_comm] using (div_le_iff₀ ht).1 h
  have hm := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-S)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
  exact hm

/-- **Proposition B″**, with the threshold base written in the parameters
of Lemma A. The result is uniform over every shift `s ∈ [-1,0]`, and over
all row dimensions whose deficit is at most `j`. -/
theorem kernel_threshold_base {δ ν ε ε₁ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hε : 0 < ε) (hεsmall : ε < 1 / 12) (hεδ : 2 * ε < δ)
    (hε₁ : 0 < ε₁) (hε₁small : ε₁ < 1 / 2) :
    ∃ w L : ℝ, 0 < w ∧ 1 ≤ L ∧ ∀ j : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n m : ℕ, n₀ ≤ n → m ≤ n → n - m ≤ j →
        ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        ∀ s : ℝ, -1 ≤ s → s ≤ 0 →
          prob (bernMat p (Fin m) (Fin n))
            (NearFair.Rectangular.BadThreshold p s L δ ν
              (((1 / 2 : ℝ) + ε₁) ^ (1 - 6 * ε))) ≤ ξ ^ n := by
  obtain ⟨Ct, hCt, htens⟩ := exists_tensWith
  obtain ⟨nAdm, K₆, hnAdm, hK₆, hAdm⟩ :=
    Lattice5.admissibilityOfA_holds δ ν hδ hδ1 hν hν1
  obtain ⟨L₄, hL₄, hLat⟩ := lattice_count hδ hδ1 hε hεsmall hεδ hε₁ hε₁small hK₆
  let L := max (NearFair.uniformThresholdConstant δ ν) (240 * L₄ / ν)
  have hLthr : NearFair.uniformThresholdConstant δ ν ≤ L := le_max_left _ _
  have hL : 1 ≤ L := (NearFair.uniformThresholdConstant_ge_one δ ν).trans hLthr
  have hLround : 6 * (5 * L₄) ≤ (1 / 8 : ℝ) * L * ν := by
    have h := mul_le_mul_of_nonneg_right (le_max_right
      (NearFair.uniformThresholdConstant δ ν) (240 * L₄ / ν)) hν.le
    rw [div_mul_cancel₀ _ hν.ne'] at h
    change 240 * L₄ ≤ L * ν at h
    linarith only [h]
  let w := min (NearFair.thinningWindow ε) (1 / 4)
  have hw : 0 < w := lt_min (NearFair.thinningWindow_pos hε) (by norm_num)
  let γ : ℝ := 1 - 6 * ε
  let b : ℝ := ((1 / 2 : ℝ) + ε₁) ^ γ
  have hγ : 0 < γ := by dsimp [γ]; linarith only [hεsmall]
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith only [hε]
  have hq0 : (0 : ℝ) < 1 / 2 + ε₁ := by linarith only [hε₁]
  have hq1 : (1 / 2 : ℝ) + ε₁ ≤ 1 := by linarith only [hε₁small]
  have hb : (1 / 2 : ℝ) ≤ b := by
    have h := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hγ1
    rw [Real.rpow_one] at h
    exact (by linarith only [hε₁] : (1 / 2 : ℝ) ≤ 1 / 2 + ε₁).trans h
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  refine ⟨w, L, hw, hL, ?_⟩
  intro j ξ hξ
  let t : ℝ := ξ / 4
  have ht : 0 < t := div_pos hξ (by norm_num)
  obtain ⟨Q, hQ, hQsmall⟩ := exists_mul_exp_neg_le (B := 81) ht
  let Kn : ℝ := 4 * (Q + 1)
  have hKn : 1 ≤ Kn := by dsimp [Kn]; linarith only [hQ]
  have hspec : 81 * Real.exp (-(Kn ^ 2 / 16)) ≤ t := by
    have hKQ : Q ≤ Kn ^ 2 / 16 := by dsimp [Kn]; nlinarith only [hQ]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hKQ]))
      (by norm_num : (0 : ℝ) ≤ 81)).trans hQsmall
  let C := NearFair.Rectangular.tensorBase Ct 20 Kn * L
  have hC : 0 ≤ C := mul_nonneg
    (NearFair.Rectangular.tensorBase_pos hCt (by norm_num) (by linarith only [hKn])).le
    (by linarith only [hL])
  obtain ⟨S, hS, hSsmall⟩ := exists_mul_exp_neg_le
    (B := 16 * K₆ * max 1 C * (2 : ℝ) ^ j) ht
  let M : ℝ := (S + 1) / γ
  have hM : 1 ≤ M := (le_div_iff₀ hγ).2 (by linarith only [hS, hγ1])
  have hMeq : M * (1 - 6 * ε) - 1 = S := by
    change (S + 1) / γ * γ - 1 = S
    rw [div_mul_cancel₀ _ hγ.ne']
    ring
  obtain ⟨nLat, hnLat, hLatM⟩ := hLat M hM
  obtain ⟨nPoly, hPoly⟩ := exists_poly_mul_pow_le (a := t) (b := ξ) ht
    (by dsimp [t]; linarith only [hξ]) 2
  let cap : ℝ := 400 * (1 / (Real.sqrt δ * ν)) ^ 2
  let n₀ := nAdm + nLat + nPoly + ⌈1 / δ⌉₊ + ⌈cap⌉₊ + 2 * j + 4
  refine ⟨n₀, by dsimp [n₀]; omega, ?_⟩
  intro n m hn hmn hdef p hpw hp1 s hs0 hs1
  have hn2 : 2 ≤ n := by dsimp [n₀] at hn; omega
  have hn4 : 4 ≤ n := by dsimp [n₀] at hn; omega
  have hn4m : n ≤ 4 * m := by dsimp [n₀] at hn; omega
  have hnA : nAdm ≤ n := by dsimp [n₀] at hn; omega
  have hnL : nLat ≤ n := by dsimp [n₀] at hn; omega
  have hnP : nPoly ≤ n := by dsimp [n₀] at hn; omega
  have hnδ : ⌈1 / δ⌉₊ ≤ n := by dsimp [n₀] at hn; omega
  have hncap : cap ≤ (n : ℝ) := (Nat.le_ceil cap).trans
    (by exact_mod_cast (show ⌈cap⌉₊ ≤ n by dsimp [n₀] at hn; omega))
  have hp14 : (1 / 4 : ℝ) ≤ p := by
    have hmin : w ≤ 1 / 4 := min_le_right _ _
    linarith only [hpw, hmin]
  have hp0 : 0 < p := by linarith only [hp14]
  have hpthin : 1 / 2 - NearFair.thinningWindow ε ≤ p := by
    have hmin : w ≤ NearFair.thinningWindow ε := min_le_left _ _
    linarith only [hpw, hmin]
  have hδn : 1 / (n : ℝ) ≤ δ := one_div_cast_le hδ (by omega) hnδ
  have htop : ν / Real.sqrt n ≤ ν / 2 := by
    apply div_sqrt_le_half hν hν
    have he : (2 * ν / ν) ^ 2 = (4 : ℝ) := by rw [mul_div_cancel_right₀ _ hν.ne']; norm_num
    simpa only [he, Nat.ceil_ofNat] using hn4
  have htop1 : ν / Real.sqrt n ≤ 1 := htop.trans (by linarith only [hν1])
  have hthreshold : ∀ x ∈ Incomp n δ ν, threshold p x L ≤ ν / Real.sqrt n :=
    fun x hx => NearFair.threshold_le_uniform hp14 hp1 hδ hν hLthr hx
  have hlevel (T : ℝ) (hlo : b ^ n ≤ T) (hhi : T ≤ ν / Real.sqrt n) :
      prob (bernMat p (Fin m) (Fin n))
        (NearFair.Rectangular.LevelEvent p s L δ ν T) ≤ t ^ n + t ^ n := by
    have hT : 0 < T := (pow_pos hb0 n).trans_le hlo
    have hT2 : T ≤ ν / 2 := hhi.trans htop
    obtain ⟨N, hN, hN1, _, hNlo, _⟩ := Lattice5.floor_facts hT hT2
    have hNr : (N : ℝ) ≤ ν / T := by linarith only [hNlo]
    have hNcap : (N : ℝ) ≤ (b ^ n)⁻¹ := by
      calc (N : ℝ) ≤ ν / T := hNr
        _ ≤ 1 / T := div_le_div_of_nonneg_right hν1 hT.le
        _ ≤ (b ^ n)⁻¹ := by simpa only [one_div] using inv_anti₀ (pow_pos hb0 n) hlo
    have hNtwo : (N : ℝ) ≤ (2 : ℝ) ^ n := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hb n
      have hi := inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) hpow
      exact hNcap.trans (by simpa [inv_pow] using hi)
    have hNT : (N : ℝ) * T ≤ 1 := ((le_div_iff₀ hT).1 hNr).trans hν1
    have hAd := hAdm n hnA T hT hT2
    have hMax := NearFair.boxA_max_le_half hδ hδ1 hν hν1 hncap hT hT2
    have hAnti := hLatM n N hnL hN1 hNcap p hp0.le hp1 hpthin (boxA n δ ν T)
      (by simpa only [hN] using hAd) (by simpa only [hN] using hMax)
    rw [hMeq] at hAnti
    have hAnti' : ((setD p (5 * L₄) n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ) ≤
        Real.exp (-(S * (n : ℝ))) * ((Fintype.piFinset (boxA n δ ν T)).card : ℝ) := by
      simpa only [setD, hN] using hAnti
    have hlev := NearFair.Rectangular.prob_levelEvent_le
      (Ct := Ct) (C₅₃ := 20) (c₅₃ := 1 / 8) (C₅₄ := 16)
      (L₄₃ := 5 * L₄) (K := K₆) (M := S) (Knorm := Kn)
      hCt htens (by norm_num) (by norm_num) (by norm_num)
      Rounding.spvExists_holds (Lattice5.permutationsCorollaryWith_holds 20 (1 / 8))
      hn2 hmn hn4m hKn hp0 hp1 hs0 hs1 hL hδn hδ1 hν hν1 hT hT2 hLround hAd hAnti'
    have hspectral := NearFair.Rectangular.spectral_term_le (K := Kn) hmn
    have hlattice := NearFair.Rectangular.lattice_term_le
      (M := S) (n := n) (m := m) (N := N) (j := j)
      (by linarith only [hK₆] : 0 ≤ K₆) hC hT.le hmn hdef hNT hNtwo
    rw [← hN] at hlattice
    have hs : (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(Kn ^ 2 * n / 16)) ≤ t ^ n :=
      hspectral.trans (pow_le_pow_left₀ (by positivity) hspec n)
    have hl : (16 : ℝ) ^ n * (Real.exp (-(S * n)) *
        (K₆ * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n) * (C * T) ^ m ≤ t ^ n :=
      hlattice.trans (pow_le_pow_left₀ (by positivity) hSsmall n)
    exact hlev.trans (add_le_add hs hl)
  have hDy := NearFair.Rectangular.prob_badThreshold_le_of_levels hp0.le
    (by linarith only [hp1]) hb htop1 (by positivity : 0 ≤ t ^ n + t ^ n) hthreshold hlevel
  have hnp : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have htPow : 0 ≤ t ^ n := pow_nonneg ht.le n
  have hpoly : ((n : ℝ) + 1) * (t ^ n + t ^ n) ≤ 2 * ((n : ℝ) + 1) ^ 2 * t ^ n := by
    have hc : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hnp]
    have h := mul_le_mul_of_nonneg_right hc htPow
    nlinarith only [h]
  exact hDy.trans (hpoly.trans (hPoly n hnP))

/-- The lattice exponent may be chosen below every prescribed base above
`1/2`. All restrictions on the thinning parameter are imposed at once. -/
theorem exists_lattice_base_lt {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε ε₁ : ℝ, 0 < ε ∧ ε < 1 / 12 ∧ 2 * ε < δ ∧
      0 < ε₁ ∧ ε₁ < 1 / 2 ∧
      ((1 / 2 : ℝ) + ε₁) ^ (1 - 6 * ε) < 1 / 2 + η := by
  let f : ℝ → ℝ := fun t => ((1 / 2 : ℝ) + t) ^ (1 - 6 * t)
  have hf : ContinuousAt f 0 := by
    apply ContinuousAt.rpow
    · fun_prop
    · fun_prop
    · left; norm_num
  obtain ⟨r, hr, hfnear⟩ := Metric.continuousAt_iff.1 hf η hη
  let ε := min (r / 2) (min (δ / 4) (1 / 24))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hεr : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr])
  have hεδ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεsmall : ε ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
  have hdist : dist ε 0 < r := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hε] using hεr
  have hnear := hfnear hdist
  have hf0 : f 0 = (1 / 2 : ℝ) := by norm_num [f]
  rw [hf0, Real.dist_eq] at hnear
  refine ⟨ε, ε, hε, by linarith only [hεsmall], by linarith only [hεδ, hδ],
    hε, by linarith only [hεsmall], ?_⟩
  have h := (abs_lt.mp hnear).2
  dsimp [f] at h
  linarith only [h]

/-- **Proposition B″** with any threshold base `1/2 + η`. Its lattice
constant and positive bias window are fixed before the row deficit and
the requested exponential error. -/
theorem kernel_threshold {δ ν η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) (hη : 0 < η) :
    ∃ w L : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ 1 ≤ L ∧ ∀ j : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n m : ℕ, n₀ ≤ n → m ≤ n → n - m ≤ j →
        ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        ∀ s : ℝ, -1 ≤ s → s ≤ 0 →
          prob (bernMat p (Fin m) (Fin n))
            (NearFair.Rectangular.BadThreshold p s L δ ν (1 / 2 + η)) ≤ ξ ^ n := by
  obtain ⟨ε, ε₁, hε, hεsmall, hεδ, hε₁, hε₁small, hb⟩ := exists_lattice_base_lt hδ hη
  obtain ⟨w, L, hw, hL, hK⟩ := kernel_threshold_base
    hδ hδ1 hν hν1 hε hεsmall hεδ hε₁ hε₁small
  refine ⟨min w (1 / 4), L, lt_min hw (by norm_num), min_le_right _ _, hL, ?_⟩
  intro j ξ hξ
  obtain ⟨n₀, hn₀, hK⟩ := hK j ξ hξ
  refine ⟨n₀, hn₀, ?_⟩
  intro n m hn hmn hdef p hpw hp1 s hs0 hs1
  have hpw' : 1 / 2 - w ≤ p := by
    have h := min_le_left w (1 / 4)
    linarith only [hpw, h]
  have hp0 : 0 ≤ p := by
    have h := min_le_right w (1 / 4)
    linarith only [hpw, h]
  have hpone : p ≤ 1 := by linarith only [hp1]
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (by linarith only [hε₁] : (0 : ℝ) ≤ 1 / 2 + ε₁) (1 - 6 * ε)) hb.le n
  have hmono := prob_mono (isLaw_bernMat hp0 hpone (Fin m) (Fin n)).nonneg
    (fun A (hA : NearFair.Rectangular.BadThreshold p s L δ ν (1 / 2 + η) A) =>
      (show NearFair.Rectangular.BadThreshold p s L δ ν
        (((1 / 2 : ℝ) + ε₁) ^ (1 - 6 * ε)) A from by
        obtain ⟨x, hx, hker, hthr⟩ := hA
        exact ⟨x, hx, hker, hpow.trans_lt hthr⟩))
  exact hmono.trans (hK n m hn hmn hdef p hpw' hp1 s hs0 hs1)

end

end FiniteMath.NearFair.Analytic
