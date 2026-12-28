module

public import Review.ExpansionProjection.Level
public import Review.RareZero.Kernel

@[expose] public section

namespace RareZero.Projection

open Tikhomirov Tikhomirov.Compressible Tikhomirov.TheoremA Finset

noncomputable section

open FiniteMath.NearFair.Analytic

/-!
# Uniform atom threshold with a prescribed image subspace

The target cover contributes at most (4^r)^n. The free exponential
constant in the lattice count absorbs this factor without changing
the ternary density window or the final threshold constant.
-/

def ProjectedBad {m : ℕ} (V : Target m) (ρ L δ ν b : ℝ) {n : ℕ} (A : Fin m → Fin n → Option Bool) : Prop :=
  ∃ x ∈ Incomp n δ ν, WithLp.toLp 2 ((ternaryRealMat A).mulVec x) ∈ V ∧ b ^ n < ternaryThreshold ρ x L

theorem prob_projected_of_levels {ρ L δ ν b T₀ q : ℝ} {m n : ℕ} (V : Target m)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 1 / 2 ≤ b) (hT₀ : T₀ ≤ 1)
    (hq : 0 ≤ q)
    (hthr : ∀ x ∈ Incomp n δ ν, ternaryThreshold ρ x L ≤ T₀)
    (hlev : ∀ T : ℝ, b ^ n ≤ T → T ≤ T₀ →
      prob (ternaryMat ρ m n) (ProjectedLevel V ρ L δ ν T) ≤ q) :
    prob (ternaryMat ρ m n) (ProjectedBad V ρ L δ ν b) ≤
      ((n : ℝ) + 1) * q := by
  classical
  let J := (range (n + 1)).filter (fun j => b ^ n ≤ T₀ / 2 ^ j)
  have hbottom : T₀ / 2 ^ (n + 1) ≤ b ^ n := by
    calc T₀ / 2 ^ (n + 1) ≤ 1 / 2 ^ (n + 1) :=
        div_le_div_of_nonneg_right hT₀ (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [div_pow, one_pow]
      _ ≤ (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      _ ≤ b ^ n := pow_le_pow_left₀ (by norm_num) hb n
  have hsub : ∀ A : Fin m → Fin n → Option Bool, ProjectedBad V ρ L δ ν b A →
      ∃ j ∈ J, ProjectedLevel V ρ L δ ν (T₀ / 2 ^ j) A := by
    intro A hA
    obtain ⟨x, hx, hk, ht⟩ := hA
    rcases dyadic_cases (hthr x hx) n with h | ⟨j, hj, hlow, hupp⟩
    · exact False.elim (not_lt_of_ge (h.trans hbottom) ht)
    · exact ⟨j, mem_filter.mpr ⟨hj, ht.le.trans hupp⟩, x, hx, hk, hlow, hupp⟩
  have hlaw := isLaw_ternaryMat hρ0 hρ1 m n
  have hsum := (prob_mono hlaw.nonneg hsub).trans
    (prob_exists_le hlaw.nonneg J (fun j A => ProjectedLevel V ρ L δ ν (T₀ / 2 ^ j) A))
  have hbound : ∀ j ∈ J,
      prob (ternaryMat ρ m n) (ProjectedLevel V ρ L δ ν (T₀ / 2 ^ j)) ≤ q := by
    intro j hj
    have hlow := (mem_filter.mp hj).2
    have hTnonneg : 0 ≤ T₀ := by
      have hpow : 0 < b ^ n := pow_pos (by linarith) n
      have hpos : 0 < T₀ / 2 ^ j := lt_of_lt_of_le hpow hlow
      have hh := (lt_div_iff₀ (show (0 : ℝ) < 2 ^ j by positivity)).mp hpos
      simpa only [zero_mul] using hh.le
    apply hlev _ hlow
    exact div_le_self hTnonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hcard : J.card ≤ n + 1 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  calc prob (ternaryMat ρ m n) (ProjectedBad V ρ L δ ν b)
      ≤ ∑ j ∈ J, prob (ternaryMat ρ m n) (ProjectedLevel V ρ L δ ν (T₀ / 2 ^ j)) := hsum
    _ ≤ ∑ _j ∈ J, q := sum_le_sum hbound
    _ = (J.card : ℝ) * q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * q := by
      apply mul_le_mul_of_nonneg_right _ hq
      exact_mod_cast hcard

theorem subspace_threshold_base {δ ν ε ε₁ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hε : 0 < ε) (hεsmall : ε < 1 / 12) (hεδ : 2 * ε < δ)
    (hε₁ : 0 < ε₁) (hε₁small : ε₁ < 1 / 2) :
    ∃ w L : ℝ, 0 < w ∧ 1 ≤ L ∧ ∀ j r : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n m : ℕ, n₀ ≤ n → m ≤ n → n - m ≤ j →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ w → ∀ V : Target m, Module.finrank ℝ V ≤ r →
          prob (ternaryMat ρ m n)
            (ProjectedBad V ρ L δ ν
              (((1 / 2 : ℝ) + ε₁) ^ (1 - 6 * ε))) ≤ ξ ^ n := by
  obtain ⟨nAdm, K₆, hnAdm, hK₆, hAdm⟩ :=
    Lattice5.admissibilityOfA_holds δ ν hδ hδ1 hν hν1
  obtain ⟨L₄, hL₄, hLat⟩ := RareZero.lattice_count hδ hδ1 hε hεsmall hεδ hε₁ hε₁small hK₆
  let L := max (ternaryThresholdConstant δ ν) (240 * L₄ / ν)
  have hLthr : ternaryThresholdConstant δ ν ≤ L := le_max_left _ _
  have hL : 1 ≤ L := (ternaryThresholdConstant_ge_one δ ν).trans hLthr
  have hLround : 6 * (5 * L₄) ≤ (1 / 8 : ℝ) * L * ν := by
    have h := mul_le_mul_of_nonneg_right (le_max_right
      (ternaryThresholdConstant δ ν) (240 * L₄ / ν)) hν.le
    rw [div_mul_cancel₀ _ hν.ne'] at h
    change 240 * L₄ ≤ L * ν at h
    linarith only [h]
  let w := min (zeroWindow ε) (1 / 2)
  have hw : 0 < w := lt_min (zeroWindow_pos hε) (by norm_num)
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
  intro j r ξ hξ
  let t : ℝ := ξ / 4
  have ht : 0 < t := div_pos hξ (by norm_num)
  obtain ⟨Q, hQ, hQsmall⟩ := exists_mul_exp_neg_le (B := 81) ht
  let Kn : ℝ := 4 * (Q + 1)
  have hKn : 1 ≤ Kn := by dsimp [Kn]; linarith only [hQ]
  have hspec : 81 * Real.exp (-(Kn ^ 2 / 16)) ≤ t := by
    have hKQ : Q ≤ Kn ^ 2 / 16 := by dsimp [Kn]; nlinarith only [hQ]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hKQ]))
      (by norm_num : (0 : ℝ) ≤ 81)).trans hQsmall
  let C := tensorBase Kn * L
  have hC : 0 ≤ C := mul_nonneg
    (tensorBase_pos (by linarith only [hKn])).le
    (by linarith only [hL])
  obtain ⟨S, hS, hSsmall⟩ := exists_mul_exp_neg_le
    (B := 16 * (K₆ * 4 ^ r) * max 1 C * (2 : ℝ) ^ j) ht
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
  intro n m hn hmn hdef ρ hρ0 hρw V hr
  have hn2 : 2 ≤ n := by dsimp [n₀] at hn; omega
  have hn4 : 4 ≤ n := by dsimp [n₀] at hn; omega
  have hn4m : n ≤ 4 * m := by dsimp [n₀] at hn; omega
  have hnA : nAdm ≤ n := by dsimp [n₀] at hn; omega
  have hnL : nLat ≤ n := by dsimp [n₀] at hn; omega
  have hnP : nPoly ≤ n := by dsimp [n₀] at hn; omega
  have hnδ : ⌈1 / δ⌉₊ ≤ n := by dsimp [n₀] at hn; omega
  have hncap : cap ≤ (n : ℝ) := (Nat.le_ceil cap).trans
    (by exact_mod_cast (show ⌈cap⌉₊ ≤ n by dsimp [n₀] at hn; omega))
  have hρhalf : ρ ≤ 1 / 2 := hρw.trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := by linarith only [hρhalf]
  have hρthin : ρ ≤ zeroWindow ε := hρw.trans (min_le_left _ _)
  have hδn : 1 / (n : ℝ) ≤ δ := one_div_cast_le hδ (by omega) hnδ
  have htop : ν / Real.sqrt n ≤ ν / 2 := by
    apply div_sqrt_le_half hν hν
    have he : (2 * ν / ν) ^ 2 = (4 : ℝ) := by rw [mul_div_cancel_right₀ _ hν.ne']; norm_num
    simpa only [he, Nat.ceil_ofNat] using hn4
  have htop1 : ν / Real.sqrt n ≤ 1 := htop.trans (by linarith only [hν1])
  have hthreshold : ∀ x ∈ Incomp n δ ν, ternaryThreshold ρ x L ≤ ν / Real.sqrt n :=
    fun x hx => ternaryThreshold_le_uniform hρ0 hρhalf hδ hν hLthr hx
  have hlevel (T : ℝ) (hlo : b ^ n ≤ T) (hhi : T ≤ ν / Real.sqrt n) :
      prob (ternaryMat ρ m n)
        (ProjectedLevel V ρ L δ ν T) ≤ t ^ n + t ^ n := by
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
    have hAnti := hLatM n N hnL hN1 hNcap ρ hρ0 hρthin (boxA n δ ν T)
      (by simpa only [hN] using hAd) (by simpa only [hN] using hMax)
    rw [hMeq] at hAnti
    have hAnti' : ((netD ρ (5 * L₄) n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)).card : ℝ) ≤
        Real.exp (-(S * (n : ℝ))) * ((Fintype.piFinset (boxA n δ ν T)).card : ℝ) := by
      simpa only [netD, hN] using hAnti
    have hlev := projected_level_le
      (L₄ := 5 * L₄) (K := K₆) (M := S) (Knorm := Kn)
      hn2 hn4m hKn hρ0 hρ1 hL hδn hδ1 hν hT hT2 hLround hAd V hr
      ((pow_le_pow_left₀ (by norm_num) hb n).trans hlo) hAnti'
    have hspectral := NearFair.Rectangular.spectral_term_le (K := Kn) hmn
    have hlattice := NearFair.Rectangular.lattice_term_le
      (M := S) (n := n) (m := m) (N := N) (j := j)
      (mul_nonneg (by linarith only [hK₆] : 0 ≤ K₆) (by positivity : (0 : ℝ) ≤ 4 ^ r)) hC hT.le hmn hdef hNT hNtwo
    rw [← hN] at hlattice
    have hs : (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(Kn ^ 2 * n / 16)) ≤ t ^ n :=
      hspectral.trans (pow_le_pow_left₀ (by positivity) hspec n)
    have hl : (16 : ℝ) ^ n * (Real.exp (-(S * n)) *
        (K₆ * 4 ^ r * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n) * (C * T) ^ m ≤ t ^ n :=
      hlattice.trans (pow_le_pow_left₀ (by positivity) hSsmall n)
    exact hlev.trans (add_le_add hs hl)
  have hDy := prob_projected_of_levels V hρ0 hρ1 hb htop1 (by positivity : 0 ≤ t ^ n + t ^ n) hthreshold hlevel
  have hnp : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have htPow : 0 ≤ t ^ n := pow_nonneg ht.le n
  have hpoly : ((n : ℝ) + 1) * (t ^ n + t ^ n) ≤ 2 * ((n : ℝ) + 1) ^ 2 * t ^ n := by
    have hc : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hnp]
    have h := mul_le_mul_of_nonneg_right hc htPow
    nlinarith only [h]
  exact hDy.trans (hpoly.trans (hPoly n hnP))

/-- The threshold for the biased transfer, uniform over any prescribed
target subspace with a fixed dimension bound. -/
theorem subspace_threshold {δ ν η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) (hη : 0 < η) :
    ∃ w L : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ 1 ≤ L ∧ ∀ j r : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n m : ℕ, n₀ ≤ n → m ≤ n → n - m ≤ j →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ w → ∀ V : Target m, Module.finrank ℝ V ≤ r →
          prob (ternaryMat ρ m n)
            (ProjectedBad V ρ L δ ν (1 / 2 + η)) ≤ ξ ^ n := by
  obtain ⟨ε, ε₁, hε, hεsmall, hεδ, hε₁, hε₁small, hb⟩ :=
    exists_lattice_base_lt hδ hη
  obtain ⟨w, L, hw, hL, hK⟩ := subspace_threshold_base
    hδ hδ1 hν hν1 hε hεsmall hεδ hε₁ hε₁small
  refine ⟨min w (1 / 2), L, lt_min hw (by norm_num), min_le_right _ _, hL, ?_⟩
  intro j r ξ hξ
  obtain ⟨n₀, hn₀, hK⟩ := hK j r ξ hξ
  refine ⟨n₀, hn₀, ?_⟩
  intro n m hn hmn hdef ρ hρ0 hρw V hr
  have hρw' : ρ ≤ w := hρw.trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := le_trans (hρw.trans (min_le_right _ _)) (by norm_num)
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (by linarith only [hε₁] : (0 : ℝ) ≤ 1 / 2 + ε₁) (1 - 6 * ε)) hb.le n
  have hmono := prob_mono (isLaw_ternaryMat hρ0 hρ1 m n).nonneg
    (fun A (hA : ProjectedBad V ρ L δ ν (1 / 2 + η) A) =>
      (show ProjectedBad V ρ L δ ν (((1 / 2 : ℝ) + ε₁) ^ (1 - 6 * ε)) A from by
        obtain ⟨x, hx, hker, hthr⟩ := hA
        exact ⟨x, hx, hker, hpow.trans_lt hthr⟩))
  exact hmono.trans (hK n m hn hmn hdef ρ hρ0 hρw' V hr)


end

end RareZero.Projection
