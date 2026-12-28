module

public import Review.SymmNamingProof.Short

@[expose] public section

/-! # Integer growth in (65) at `K = K₀` -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module FiniteMath.SymmCount
open scoped Classical Pointwise

variable {s d : ℕ}

theorem span_le_dim {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y) :
    finrank ℚ (Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
      ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ))))) ≤ d := by
  have h1 : Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
      ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))) ≤
      Submodule.span ℚ (Set.range fun k i => (vecs e k i : ℚ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hm : x ∈ diffLattice Y := Submodule.subset_span hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun k => ((e.symm ⟨x, hm⟩) k : ℚ), ?_⟩
    funext i
    have := frame_coord e (e.symm ⟨x, hm⟩) i
    rw [LinearEquiv.apply_symm_apply] at this
    have h6 : x i = _ := this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast h6.symm
  refine (Submodule.finrank_mono h1).trans ?_
  have := finrank_range_le_card (R := ℚ) (fun k i => (vecs e k i : ℚ))
  rw [Fintype.card_fin] at this
  exact this

/-- Sums of `m ≤ n` coordinate vectors inject into sums of `n` points. -/
theorem sums_le_sumset {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y)
    {y₀ : Fin s → ℤ} (h0 : y₀ ∈ Y) {z : (Fin s → ℤ) → (Fin d → ℤ)} (hz : Coords e y₀ z)
    {m n : ℕ} (hmn : m ≤ n) : (sums m (Y.image z)).card ≤ (sums n Y).card := by
  have hz0 : z y₀ = 0 := by
    apply e.injective; apply Subtype.ext
    rw [hz.eq y₀ h0, map_zero, sub_self]; rfl
  have h1 : sums m (Y.image z) ⊆ sums n (Y.image z) := by
    intro t ht
    have h2 : (0 : Fin d → ℤ) ∈ sums (n-m) (Y.image z) :=
      mem_sums.mpr ⟨fun _ => 0, fun _ => Finset.mem_image.mpr ⟨y₀, h0, hz0⟩, by simp⟩
    have := sums_add ht h2
    rwa [add_zero, Nat.add_sub_cancel' hmn] at this
  refine (Finset.card_le_card h1).trans ?_
  refine Finset.card_le_card_of_injOn (fun t => (e t).1 + n • y₀) ?_ ?_
  · intro t ht
    obtain ⟨g, hg, rfl⟩ := mem_sums.mp (Finset.mem_coe.mp ht)
    have hg' : ∀ j, ∃ y ∈ Y, z y = g j := fun j => Finset.mem_image.mp (hg j)
    choose y hy hyz using hg'
    refine Finset.mem_coe.mpr (mem_sums.mpr ⟨y, hy, ?_⟩)
    have : ∀ j, (e (g j)).1 = y j - y₀ := fun j => by rw [← hyz j, hz.eq _ (hy j)]
    change _ = (e (∑ j, g j)).1 + n • y₀
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [this, Finset.sum_sub_distrib]
    simp
  · intro t _ t' _ h
    exact e.injective (Subtype.ext (add_right_cancel h))

theorem growth_arith {s d J lp ls lM Λ M θ c : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hds : d ≤ s)
    (hΛ : 1 ≤ Λ) (hlp : 0 ≤ lp) (hlM0 : 0 ≤ lM) (hlM : lM ≤ 3*c*Λ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hθ : θ * ls ≤ 1) (hJ : ls ≤ J * lp + lM + lp) (hMJ : 8*M*J ≤ s) :
    d * ls - (2 + lp + 3*c) * (s*Λ) ≤ J * ((1-θ) * (d*lp) - 8*M) := by
  have a1 : (1-θ) * d * ls ≤ (1-θ) * d * (J*lp + lM + lp) :=
    mul_le_mul_of_nonneg_left hJ (mul_nonneg (by linarith) hd)
  have a2 : 0 ≤ θ * d * (lM + lp) := by positivity
  have a3 : d * (θ*ls) ≤ d * 1 := mul_le_mul_of_nonneg_left hθ hd
  have b1 : d * ls - 2*s - d*(lM+lp) ≤ J * ((1-θ) * (d*lp) - 8*M) := by nlinarith
  have b2 : d*(lM+lp) ≤ s*(lM+lp) := mul_le_mul_of_nonneg_right hds (by linarith)
  have b3 : s * lM ≤ s * (3*c*Λ) := mul_le_mul_of_nonneg_left hlM hs
  have b4 : 0 ≤ s * (2+lp) * (Λ - 1) := mul_nonneg (mul_nonneg hs (by linarith)) (by linarith)
  nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem integer_growth (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ C' : ℝ, ∀ s : ℕ, 1 ≤ s → ∀ Y : Finset (Fin s → ℤ), IsCube Y →
      ∀ y₀ ∈ Y, LatSpread p (⌈bigT s ^ 2⌉₊ : ℝ) Y y₀ →
        (finrank ℚ (Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
          ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ))))) : ℝ) * Real.logb 2 s -
            C' * (s * Real.logb 2 (2 * bigT s)) ≤ Real.logb 2 (sums s Y).card := by
  obtain ⟨c, hc⟩ := SymmNaming.growth (p := p) C hFR
  have hp2 := (Fact.out : p.Prime).two_le
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlp : 0 < Real.logb 2 (p:ℝ) := Real.logb_pos (by norm_num) hp1
  have hlp1 : 1 ≤ Real.logb 2 (p:ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by exact_mod_cast hp2 : (2:ℝ) ≤ p)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  obtain ⟨s₁, hs₁⟩ := scale_small (8 * 4^c) (3*c+1)
  have hL : 0 ≤ Real.logb 2 ((s₁:ℝ)+2) := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s₁])
  refine ⟨2 + Real.logb 2 p + 3*c + Real.logb 2 ((s₁:ℝ)+2), fun s hs Y hY y₀ h0 hsp => ?_⟩
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  set d := latDim Y
  let e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y := frame Y
  obtain ⟨z, hz⟩ := exists_coords e h0
  have hds : d ≤ s := latDim_le Y
  have hdd := span_le_dim e
  set D := finrank ℚ (Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
          ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))))
  have hDs : (D:ℝ) ≤ s := by exact_mod_cast hdd.trans hds
  have hls0 : 0 ≤ Real.logb 2 (s:ℝ) := Real.logb_nonneg (by norm_num) hs1
  set T := bigT s with hTdef
  have hT1 : 1 ≤ T := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by linarith : (2:ℝ) ≤ (s:ℝ) + 2)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hΛ : 1 ≤ Real.logb 2 (2*T) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by linarith : (2:ℝ) ≤ 2*T)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hbase : (0:ℝ) ≤ 2 + Real.logb 2 p + 3*c := by positivity
  have hsΛ : (s:ℝ) ≤ s * Real.logb 2 (2*T) := by nlinarith
  by_cases hsmall : s < max 2 s₁
  · -- small `s`
    have h1 : 0 ≤ Real.logb 2 ((sums s Y).card : ℝ) := by
      apply Real.logb_nonneg (by norm_num)
      have : 0 < (sums s Y).card := Finset.card_pos.mpr
        ⟨∑ _i : Fin s, y₀, mem_sums.mpr ⟨fun _ => y₀, fun _ => h0, rfl⟩⟩
      exact_mod_cast this
    have h2 : Real.logb 2 (s:ℝ) ≤ Real.logb 2 ((s₁:ℝ)+2) := by
      refine Real.logb_le_logb_of_le (by norm_num) hs0 ?_
      have : s ≤ s₁ + 2 := by omega
      exact_mod_cast this
    have h3 : (D:ℝ) * Real.logb 2 (s:ℝ) ≤ s * Real.logb 2 ((s₁:ℝ)+2) :=
      mul_le_mul hDs h2 hls0 hs0.le
    have h4 : 0 ≤ (2 + Real.logb 2 (p:ℝ) + 3*c) * (s * Real.logb 2 (2*T)) := by positivity
    have h5 := mul_le_mul_of_nonneg_right hsΛ hL
    nlinarith
  have hs2 : 2 ≤ s := by omega
  have hbig := hs₁ s (by omega)
  rw [← hTdef] at hbig
  have hs2' : (2:ℝ) ≤ s := by exact_mod_cast hs2
  have hT : 2 ≤ T := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by linarith : (2:ℝ)^(2:ℝ) ≤ (s:ℝ) + 2)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hT0 : 0 < T := by linarith
  set K : ℝ := (⌈T^2⌉₊ : ℝ)
  have hK1 : T^2 ≤ K := Nat.le_ceil _
  have hK2 : K ≤ 2*T^2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ T^2)).le
    change K ≤ T^2 + 1 at this
    nlinarith
  obtain ⟨M, hM1, hMc', hgr⟩ := hc K (1/T) (by nlinarith) (by positivity)
    (by rw [div_lt_one hT0]; linarith)
  have hMc : (M:ℝ) ≤ (4*T^3)^c := by
    refine hMc'.trans (pow_le_pow_left₀ (by positivity) ?_ c)
    have : 2*K/(1/T) = 2*K*T := by field_simp
    rw [this]; nlinarith
  have hMT : 8 * (M:ℝ) * T ≤ s := by
    calc 8 * (M:ℝ) * T ≤ 8 * (4*T^3)^c * T := by gcongr
      _ = 8 * 4^c * T^(3*c+1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ s := hbig
  have hM1' : (1:ℝ) ≤ M := by exact_mod_cast hM1
  have hMs : M ≤ s := by
    have : (M:ℝ) ≤ s := by nlinarith
    exact_mod_cast this
  set N := s / M
  have hN1 : 1 ≤ N := (Nat.one_le_div_iff (by omega)).mpr hMs
  set J := Nat.log p N
  have hJ1 : p^J ≤ N := Nat.pow_log_le_self p (by omega)
  have hJ2 : N < p^(J+1) := Nat.lt_pow_succ_log_self (by omega) N
  have hgs := hgr d (Y.image z) (coordLaw p Y z) (coordLaw_isLaw ⟨y₀, h0⟩ z)
    (coordLaw_spread e hz hsp) (coordLaw_support z) J
  have hm : geo p M J ≤ s := by
    have h1 := geo_le (p := p) M J
    calc geo p M J ≤ M * p^J := by omega
      _ ≤ M * N := Nat.mul_le_mul_left _ hJ1
      _ ≤ s := Nat.mul_div_le s M
  have hcard : ((sums (geo p M J) (Y.image z)).card : ℝ) ≤ (sums s Y).card := by
    exact_mod_cast sums_le_sumset e h0 hz hm
  have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) (hgs.trans hcard)
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h5
  have hls : Real.logb 2 (s:ℝ) ≤ T :=
    Real.logb_le_logb_of_le (by norm_num) hs0 (by linarith)
  have hJT : (J:ℝ) ≤ T := by
    have h6 : ((p:ℝ)^J) ≤ s := by exact_mod_cast hJ1.trans (Nat.div_le_self s M)
    have h7 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h6
    rw [Real.logb_pow] at h7
    have : (J:ℝ) * 1 ≤ J * Real.logb 2 p := mul_le_mul_of_nonneg_left hlp1 (by positivity)
    linarith
  have key := growth_arith (s := s) (d := d) (J := J) (lp := Real.logb 2 p) (ls := Real.logb 2 s)
    (lM := Real.logb 2 M) (Λ := Real.logb 2 (2*T)) (M := M) (θ := 1/T) (c := c)
    hs0.le (by positivity) (by exact_mod_cast hds) hΛ hlp.le
    (Real.logb_nonneg (by norm_num) hM1') (by
      have h6 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hMc
      have h7 : Real.logb 2 (4*T^3) ≤ 3 * Real.logb 2 (2*T) := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
          (by nlinarith [pow_pos hT0 3] : 4*T^3 ≤ (2*T)^3)
        rw [Real.logb_pow] at this
        exact_mod_cast this
      rw [Real.logb_pow] at h6
      calc _ ≤ _ := h6
        _ ≤ c * (3 * Real.logb 2 (2*T)) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := by ring) (by positivity)
    (by rw [div_le_one hT0]; linarith) (by rw [one_div, inv_mul_le_iff₀ hT0]; linarith) (by
      have h6 : s ≤ M * p^(J+1) := by
        have h7 := Nat.lt_mul_div_succ s (by omega : 0 < M)
        exact h7.le.trans (Nat.mul_le_mul_left _ hJ2)
      have h8 : (s:ℝ) ≤ M * (p:ℝ)^(J+1) := by exact_mod_cast h6
      have h9 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hs0 h8
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h9
      push_cast at h9
      linarith) (by
      calc 8*(M:ℝ)*J ≤ 8*M*T := by gcongr
        _ ≤ s := hMT)
  have h10 : (D:ℝ) * Real.logb 2 s ≤ d * Real.logb 2 s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hdd) hls0
  have h11 : 0 ≤ Real.logb 2 ((s₁:ℝ)+2) * (s * Real.logb 2 (2*T)) := by positivity
  nlinarith

end FiniteMath.SymmNaming
