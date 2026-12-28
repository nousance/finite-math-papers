module

public import Review.ExpansionProjection.Kernel

@[expose] public section

/-! # The net of one level, for vectors in the coordinates of the lattice count -/

namespace RareZero.Projection

open Tikhomirov Tikhomirov.Compressible Tikhomirov.TheoremA Finset
open FiniteMath.NearFair.Analytic

noncomputable section

variable {n : ℕ}

/-- Normalizing the rounded point costs at most a factor two. -/
theorem close_of_rounding {x y : Fin n → ℝ} {c : ℝ} (hx : l2norm x = 1) (hc : 0 ≤ c)
    (hy : l2norm y ≠ 0) :
    l2norm (x - (l2norm y)⁻¹ • y) ≤ 2 * l2norm (x - c • y) := by
  have h₁ := l2norm_triangle x (c • y) ((l2norm y)⁻¹ • y)
  have h₂ : l2norm (c • y - (l2norm y)⁻¹ • y) = |c * l2norm y - 1| := by
    rw [← sub_smul, l2norm_smul, ← abs_of_nonneg (l2norm_nonneg y), ← abs_mul,
      abs_of_nonneg (l2norm_nonneg y), sub_mul, inv_mul_cancel₀ hy]
  have h₃ : |c * l2norm y - 1| ≤ l2norm (x - c • y) := by
    have h₄ := l2norm_sub_le x (x - c • y)
    have h₅ := l2norm_sub_le (c • y) (c • y - x)
    rw [sub_sub_cancel, l2norm_smul, abs_of_nonneg hc] at h₄
    rw [sub_sub_cancel, l2norm_smul, abs_of_nonneg hc, l2norm_sub_comm] at h₅
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- The level of incompressible vectors with threshold between T/2 and T. -/
def OnLevel (ρ L δ ν T : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ Incomp n δ ν ∧ T / 2 ≤ ternaryThreshold ρ x L ∧ ternaryThreshold ρ x L ≤ T

/-- Rounding of a vector to an integer point, in the scale of its own threshold. -/
def RoundsTo (ρ L : ℝ) (x : Fin n → ℝ) (Y : Fin n → ℝ) : Prop :=
  ∀ i, |Real.sqrt n / ternaryThreshold ρ x L * x i - Y i| ≤ 1

theorem rounds_close {ρ L T : ℝ} {x Y : Fin n → ℝ} (hn : 0 < n) (hx : l2norm x = 1)
    (hτ : 0 < ternaryThreshold ρ x L) (hT : ternaryThreshold ρ x L ≤ T) (hT' : T < 1)
    (h : RoundsTo ρ L x Y) : l2norm (x - (l2norm Y)⁻¹ • Y) ≤ 2 * T := by
  set τ := ternaryThreshold ρ x L
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let c := τ / Real.sqrt n
  have hc : 0 < c := div_pos hτ hs
  have hd : l2norm (x - c • Y) ≤ τ := by
    have e : x - c • Y = c • fun i => Real.sqrt n / τ * x i - Y i := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
      field_simp
    have hone : l2norm (fun i => Real.sqrt n / τ * x i - Y i) ≤ Real.sqrt n := by
      unfold l2norm
      apply Real.sqrt_le_sqrt
      calc ∑ i, (Real.sqrt n / τ * x i - Y i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
            sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).mpr (h i)
        _ = (n : ℝ) := by simp
    rw [e, l2norm_smul, abs_of_pos hc]
    calc c * _ ≤ c * Real.sqrt n := mul_le_mul_of_nonneg_left hone hc.le
      _ = τ := div_mul_cancel₀ _ hs.ne'
  have hY : l2norm Y ≠ 0 := by
    intro h0
    have h₁ := l2norm_triangle x (c • Y) 0
    rw [sub_zero, sub_zero, hx, l2norm_smul, h0, mul_zero, add_zero] at h₁
    linarith
  exact (close_of_rounding hx hc.le hY).trans (by linarith)

/-- One representative per rounded point. -/
theorem net_of_cover {ι : Type*} (I : Finset ι) (pt : ι → Fin n → ℝ) {ρ L δ ν T : ℝ}
    (hn : 0 < n) (hT : 0 < T) (hT' : T < 1)
    (hcov : ∀ x, OnLevel ρ L δ ν T x → ∃ i ∈ I, RoundsTo ρ L x (pt i)) :
    ∃ S : Finset (Fin n → ℝ), (∀ x ∈ S, OnLevel ρ L δ ν T x) ∧
      (∀ x, OnLevel ρ L δ ν T x → ∃ x' ∈ S, l2norm (x - x') ≤ 4 * T) ∧ S.card ≤ I.card := by
  classical
  let J := I.filter fun i => ∃ x, OnLevel ρ L δ ν T x ∧ RoundsTo ρ L x (pt i)
  have hJ (i : ι) (hi : i ∈ J) : ∃ x, OnLevel ρ L δ ν T x ∧ RoundsTo ρ L x (pt i) :=
    (mem_filter.mp hi).2
  choose! f hf using hJ
  have hdist {x : Fin n → ℝ} {Y : Fin n → ℝ} (hx : OnLevel ρ L δ ν T x) (h : RoundsTo ρ L x Y) :
      l2norm (x - (l2norm Y)⁻¹ • Y) ≤ 2 * T :=
    rounds_close hn (mem_sphere_iff.mp hx.1.1) (by linarith [hx.2.1]) hx.2.2 hT' h
  refine ⟨J.image f, ?_, ?_, card_image_le.trans (card_filter_le _ _)⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (hf i hi).1
  · intro x hx
    obtain ⟨i, hi, hr⟩ := hcov x hx
    have hiJ : i ∈ J := mem_filter.mpr ⟨hi, x, hx, hr⟩
    refine ⟨f i, mem_image_of_mem f hiJ, ?_⟩
    have h₁ := hdist hx hr
    have h₂ := hdist (hf i hiJ).1 (hf i hiJ).2
    rw [l2norm_sub_comm] at h₂
    linarith [l2norm_triangle x ((l2norm (pt i))⁻¹ • pt i) (f i)]

/-- Display (7.1). -/
theorem level_net {δ ν g : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hg : 1 / 2 < g) :
    ∃ w L C : ℝ, 0 < w ∧ 1 ≤ L ∧ 0 < C ∧ ∀ A : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ w →
        (∀ x ∈ Incomp n δ ν, ternaryThreshold ρ x L ≤ ν / Real.sqrt n) ∧
        ∀ T : ℝ, g ^ n ≤ T → T ≤ ν / Real.sqrt n →
          ∃ S : Finset (Fin n → ℝ), (∀ x ∈ S, OnLevel ρ L δ ν T x) ∧
            (∀ x, OnLevel ρ L δ ν T x → ∃ x' ∈ S, l2norm (x - x') ≤ 4 * T) ∧
            (S.card : ℝ) ≤ Real.exp (-(A * n)) * (C / T) ^ n := by
  obtain ⟨ε, ε₁, hε, hεsmall, hεδ, hε₁, hε₁small, hbg⟩ :=
    exists_lattice_base_lt hδ (sub_pos.mpr hg)
  rw [add_sub_cancel] at hbg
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
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by linarith only [hε₁]) _
  refine ⟨w, L, 16 * K₆, hw, hL, by linarith, fun A => ?_⟩
  let S : ℝ := max A 0
  have hS : 0 ≤ S := le_max_right _ _
  let M : ℝ := (S + 1) / γ
  have hM : 1 ≤ M := (le_div_iff₀ hγ).2 (by linarith only [hS, hγ1])
  have hMeq : M * (1 - 6 * ε) - 1 = S := by
    change (S + 1) / γ * γ - 1 = S
    rw [div_mul_cancel₀ _ hγ.ne']
    ring
  obtain ⟨nLat, hnLat, hLatM⟩ := hLat M hM
  let cap : ℝ := 400 * (1 / (Real.sqrt δ * ν)) ^ 2
  refine ⟨nAdm + nLat + ⌈1 / δ⌉₊ + ⌈cap⌉₊ + 5, ?_⟩
  intro n hn ρ hρ0 hρw
  have hn4 : 5 ≤ n := by omega
  have hncap : cap ≤ (n : ℝ) := (Nat.le_ceil cap).trans
    (by exact_mod_cast (show ⌈cap⌉₊ ≤ n by omega))
  have hρhalf : ρ ≤ 1 / 2 := hρw.trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := by linarith only [hρhalf]
  have hρthin : ρ ≤ zeroWindow ε := hρw.trans (min_le_left _ _)
  have hδn : 1 / (n : ℝ) ≤ δ := one_div_cast_le hδ (by omega) (by omega)
  have htop : ν / Real.sqrt n ≤ ν / 2 := by
    apply div_le_div_of_nonneg_left hν.le (by norm_num)
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    norm_num
    exact_mod_cast (show 4 ≤ n by omega)
  refine ⟨fun x hx => ternaryThreshold_le_uniform hρ0 hρhalf hδ hν hLthr hx, ?_⟩
  intro T hlo hhi
  have hT : 0 < T := (pow_pos (by linarith) n).trans_le hlo
  have hT2 : T ≤ ν / 2 := hhi.trans htop
  have hblo : b ^ n ≤ T := (pow_le_pow_left₀ hb0.le hbg.le n).trans hlo
  obtain ⟨N, hN, hN1, _, hNlo, _⟩ := Lattice5.floor_facts hT hT2
  have hNr : (N : ℝ) ≤ 1 / T := by
    have : ν / T ≤ 1 / T := div_le_div_of_nonneg_right hν1 hT.le
    linarith only [hNlo, this]
  have hNcap : (N : ℝ) ≤ (b ^ n)⁻¹ := hNr.trans (by
    simpa only [one_div] using inv_anti₀ (pow_pos hb0 n) hblo)
  have hAd := hAdm n (by omega) T hT hT2
  have hMax := NearFair.boxA_max_le_half hδ hδ1 hν hν1 hncap hT hT2
  have hAnti := hLatM n N (by omega) hN1 hNcap ρ hρ0 hρthin (boxA n δ ν T)
    (by simpa only [hN] using hAd) (by simpa only [hN] using hMax)
  rw [hMeq] at hAnti
  let D := netD ρ (5 * L₄) n (⌊ν / T⌋₊ - 1) (boxA n δ ν T)
  have hAnti' : (D.card : ℝ) ≤
      Real.exp (-(S * (n : ℝ))) * ((Fintype.piFinset (boxA n δ ν T)).card : ℝ) := by
    simpa only [D, netD, hN] using hAnti
  have hbox : ((Fintype.piFinset (boxA n δ ν T)).card : ℝ) ≤ (K₆ * (N : ℝ)) ^ n := by
    rw [Fintype.card_piFinset, Nat.cast_prod, ← hN]
    exact hAd.card_le
  let Perms := Lattice5.sortPerms n
  have hcard : (Perms.card : ℝ) ≤ (16 : ℝ) ^ n := by
    exact_mod_cast Lattice5.card_sortPerms_le n
  obtain ⟨X, hX, hXnet, hXc⟩ := net_of_cover (ρ := ρ) (L := L) (δ := δ) (ν := ν) (Perms ×ˢ D)
    (fun a => zvec a.1 a.2) (by omega : 0 < n) hT (by linarith) (by
      intro x hx
      obtain ⟨Y, hclose, _, hlev⟩ := ternary_scaledVector_exists hρ0 hρ1 (by omega) hL x
      obtain ⟨σ, hσ, hmem⟩ := rounded_box_permutation (by omega) hδn hδ1 hν hT hx.1 hx.2.1
        hx.2.2 hclose
      have hz : zvec σ (fun i => Y (σ i)) = fun i => (Y i : ℝ) := by
        funext i
        simp only [zvec, Equiv.apply_symm_apply]
      refine ⟨(σ, fun i => Y (σ i)), mem_product.mpr ⟨hσ, ?_⟩, ?_⟩
      · unfold D netD
        rw [mem_filter, Fintype.mem_piFinset]
        refine ⟨hmem, ?_⟩
        rw [ternaryLevy_perm ρ σ (fun i => (Y i : ℝ)), hN]
        have hhalf := Lattice5.half_threshold_ge hT hT2
        rw [hN] at hhalf
        have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
        have h1 : 5 * L₄ / N ≤ (1 / 8 : ℝ) * L * (ν / (6 * N)) := by
          rw [div_le_iff₀ hNp]
          have he : (1 / 8 : ℝ) * L * (ν / (6 * N)) * N = (1 / 8 : ℝ) * L * ν / 6 := by
            field_simp
          rw [he]
          linarith only [hLround]
        have h2 := mul_le_mul_of_nonneg_left (hhalf.trans hx.2.1)
          (show 0 ≤ (1 / 8 : ℝ) * L by positivity)
        exact h1.trans (h2.trans hlev)
      · intro i
        simp only [hz]
        exact hclose i)
  refine ⟨X, hX, hXnet, ?_⟩
  have hc : (X.card : ℝ) ≤ Perms.card * D.card := by
    rw [← Nat.cast_mul, ← card_product]
    exact_mod_cast hXc
  have hK₀ : 0 ≤ K₆ := by linarith
  calc (X.card : ℝ) ≤ Perms.card * D.card := hc
    _ ≤ 16 ^ n * (Real.exp (-(S * n)) * (K₆ * (N : ℝ)) ^ n) :=
      mul_le_mul hcard (hAnti'.trans (mul_le_mul_of_nonneg_left hbox (Real.exp_pos _).le))
        (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (-(S * n)) * (16 * K₆ * N) ^ n := by rw [mul_assoc 16, mul_pow 16]; ring
    _ ≤ Real.exp (-(A * n)) * (16 * K₆ / T) ^ n := by
      apply mul_le_mul
      · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Nat.cast_nonneg _)))
      · apply pow_le_pow_left₀ (by positivity)
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hNr (by positivity)
      · positivity
      · positivity

end

end RareZero.Projection
