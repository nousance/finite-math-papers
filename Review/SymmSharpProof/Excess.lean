module

public import Review.SymmSharpProof.Projection
public import Review.SymmCatalogueProof.Limits

@[expose] public section

/-! # Short equations on each small coordinate set

The arithmetic follows `SymmNamingProof.Short`. The difference is that
the number of coordinates k may be much smaller than the ambient s.
We choose a constant exponent α for the dictionary height and allow a
loss m/1200, where k ≤ A m and m ≥ s/T.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Module FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical Pointwise

theorem small_log_ratio {α L : ℝ} (ha : 0 < α) (hl : 0 < L) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → L * Real.logb 2 (2*scaleT s) ≤ α*scaleT s := by
  obtain ⟨s₀, -, h⟩ := omega_small (Real.sqrt (α/L)) (by positivity)
  refine ⟨s₀, fun s hs => ?_⟩
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have T0 : 0 < scaleT s := by linarith
  have nonneg : 0 ≤ Real.logb 2 (2*scaleT s) := Real.logb_nonneg one_lt_two (by linarith)
  have key := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h s hs) 2
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_le_div_iff₀ T0 hl] at key
  linarith

theorem excess_bound {k d u J lp ls lM lB T Λ α M θ c m A : ℝ}
    (hm : 0 ≤ m) (hk : k ≤ A*m) (ha : 0 < α) (hd : 0 ≤ d) (hdk : d ≤ k)
    (hT : 0 < T) (hΛ : 1 ≤ Λ) (hlp : 0 ≤ lp)
    (hlM0 : 0 ≤ lM) (hlM : lM ≤ 4*c*Λ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hθ : θ * ls ≤ 1) (hJ : ls ≤ J * lp + lM + lp) (hMJ : 8*M*J ≤ m)
    (hlB : α * (T/2) ≤ lB) (hu : 0 ≤ u)
    (hmain : u * lB + J * ((1-θ) * (d*lp) - 8*M) ≤ 2*k + d*(1+ls))
    (hsmall : (2400*(1+A*(4+lp+4*c)))*Λ ≤ α*T) :
    u ≤ m/1200 := by
  have a1 : (1-θ) * d * ls ≤ (1-θ) * d * (J*lp + lM + lp) :=
    mul_le_mul_of_nonneg_left hJ (mul_nonneg (by linarith) hd)
  have a2 : 0 ≤ θ * d * (lM + lp) := by positivity
  have a3 := mul_le_mul_of_nonneg_left hθ hd
  have b1 : u * lB ≤ m + 4*k + d*(lM+lp) := by linarith
  have b2 := mul_le_mul_of_nonneg_right (hdk.trans hk) (by positivity : 0 ≤ lM+lp)
  have b3 := mul_le_mul_of_nonneg_left hlM (hd.trans (hdk.trans hk))
  have b4 := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ m + A*m*(4+lp) by
    exact add_nonneg hm (mul_nonneg (hd.trans (hdk.trans hk)) (by positivity)))
  have b5 := mul_le_mul_of_nonneg_left hsmall hm
  have b6 := mul_le_mul_of_nonneg_left hlB hu
  apply le_of_mul_le_mul_right _ (show 0 < α*(T/2) by positivity)
  linarith only [b1,b2,b3,b4,b5,b6,hk]

variable {p s k : ℕ} [Fact p.Prime]
/-- Integer growth and the box bound on *all* coordinate projections.
The projection need not be injective on the words of X. -/
theorem projected_excess (C : ℕ) (hFR : FreimanRuzsa p C) {α : ℝ} (ha : 0 < α) (A : ℕ) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ (m k : ℕ), (s:ℝ)/scaleT s ≤ m → k ≤ A*m → k ≤ s →
      ∀ (X : Finset (Cube s)), Spread p X → ∀ F : Fin k → Fin s,
      (excess ⌈(s:ℝ)^α⌉₊ (toRat ((X.image intPt).image (LinearMap.funLeft ℤ ℤ F))) : ℝ) ≤
        (m:ℝ)/1200 := by
  obtain ⟨c, hc⟩ := growth (p := p) C hFR
  have hp2 := (Fact.out : p.Prime).two_le
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlp : 0 < Real.logb 2 (p:ℝ) := Real.logb_pos (by norm_num) hp1
  have hlp1 : 1 ≤ Real.logb 2 (p:ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by exact_mod_cast hp2 : (2:ℝ) ≤ p)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  obtain ⟨s₁, hs₁⟩ := scale_small (8 * 2^c) (4*c+2)
  obtain ⟨s₂,hsmall⟩ := small_log_ratio ha
    (show 0 < 2400*(1+A*(4+Real.logb 2 p+4*c)) by positivity)
  refine ⟨max (max 2 s₁) s₂, fun s hs M₀ k hmin hmax hks X hX F => ?_⟩
  let f := LinearMap.funLeft ℤ ℤ F
  let X₀ := X.image intPt
  let Y := X₀.image f
  have hcub : IsCube X₀ := by
    intro x hx i
    obtain ⟨z,-,rfl⟩ := mem_image.1 hx
    exact intPt_cube z i
  have hY : IsCube Y := by
    intro y hy i
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hy
    exact hcub x hx (F i)
  obtain ⟨x₀, hx₀⟩ := hX.1.image intPt
  let y₀ := f x₀
  have h0 : y₀ ∈ Y := mem_image_of_mem _ hx₀
  have hs2 : 2 ≤ s := by omega
  have hs2' : (2:ℝ) ≤ s := by exact_mod_cast hs2
  have hbig := hs₁ s (by omega)
  set T := scaleT s
  have hT : 2 ≤ T := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by linarith : (2:ℝ)^(2:ℝ) ≤ (s:ℝ) + 2)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hT0 : 0 < T := by linarith
  obtain ⟨M, hM1, hMc, hgr⟩ := hc (T^3) (1/T) (one_le_pow₀ (by linarith)) (by positivity)
    (by rw [div_lt_one hT0]; linarith)
  have eK : 2 * T^3 / (1/T) = 2*T^4 := by field_simp
  rw [eK] at hMc
  have hMT : 8 * (M:ℝ) * T^2 ≤ s := by
    calc 8 * (M:ℝ) * T^2 ≤ 8 * (2*T^4)^c * T^2 := by gcongr
      _ = 8 * 2^c * T^(4*c+2) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ s := hbig
  have hM1' : (1:ℝ) ≤ M := by exact_mod_cast hM1
  have hMs : M ≤ s := by
    have : (M:ℝ) ≤ s := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ T^2 by nlinarith) (by positivity : 0 ≤ (M:ℝ))]
    exact_mod_cast this
  -- coordinates
  let e := frame Y
  set d := latDim Y
  obtain ⟨z, hz⟩ := exists_coords e h0
  have hdk : d ≤ k := latDim_le Y
  have hds := hdk.trans hks
  -- digits
  set N := s / M
  have hN1 : 1 ≤ N := (Nat.one_le_div_iff (by omega)).mpr hMs
  set J := Nat.log p N
  have hJ1 : p^J ≤ N := Nat.pow_log_le_self p (by omega)
  have hJ2 : N < p^(J+1) := Nat.lt_pow_succ_log_self (by omega) N
  have hgs := hgr d (Y.image z) (coordLaw p X₀ (z ∘ f))
    (coordLaw_isLaw ⟨x₀,hx₀⟩ _) (projected_law f e hz hx₀ (hX.2 _ hx₀)) (by
      have hb := coordLaw_support (p := p) (Y := X₀) (z ∘ f)
      simpa only [Y,image_image,Function.comp_assoc] using hb) J
  set m := geo p M J
  have hm : m ≤ s := by
    have h1 := geo_le (p := p) M J
    calc m ≤ M * p^J := by omega
      _ ≤ M * N := Nat.mul_le_mul_left _ hJ1
      _ ≤ s := Nat.mul_div_le s M
  set B := ⌈(s:ℝ)^α⌉₊
  have hsω : (0:ℝ) < (s:ℝ)^α := Real.rpow_pos_of_pos (by linarith) _
  have hB : 1 ≤ B := Nat.ceil_pos.mpr hsω
  have hbox := weak_box hY e h0 hz m hB
  set u := excess B (toRat Y)
  set D := finrank ℚ (shortSpan B (toRat Y))
  have hu : u ≤ k - D - d := by
    have := dim_le_diffSpan e
    change k - finrank ℚ (diffSpan (toRat Y)) - D ≤ _
    omega
  have hΛ : 1 ≤ Real.logb 2 (2*T) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by linarith : (2:ℝ) ≤ 2*T)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  rcases Nat.eq_zero_or_pos u with hu0 | hu0
  · rw [hu0]; push_cast; positivity
  -- the box inequality for `u`
  have hS : 0 < (sums m (Y.image z)).card := by
    have : (0:ℝ) < (sums m (Y.image z)).card := lt_of_lt_of_le (by positivity) hgs
    exact_mod_cast this
  have h1 : B^u * (sums m (Y.image z)).card ≤ 4^k * (2*s)^d := by
    have h2 : B^d * (B^u * (sums m (Y.image z)).card) ≤ B^d * (4^k * (2*s)^d) := by
      calc _ = B^(d+u) * (sums m (Y.image z)).card := by rw [pow_add]; ring
        _ ≤ B^(k-D) * (sums m (Y.image z)).card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB (by omega))
        _ ≤ 4^k * B^d * (m+d)^d := hbox
        _ ≤ 4^k * B^d * (2*s)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) d)
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hs0 : (0:ℝ) < s := by linarith
  have h1' : (B:ℝ)^u * (sums m (Y.image z)).card ≤ 4^k * (2*s)^d := by exact_mod_cast h1
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1'
  have hS' : (0:ℝ) < (sums m (Y.image z)).card := by exact_mod_cast hS
  have h4 : Real.logb 2 (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^(2:ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [Real.logb_mul (by positivity) hS'.ne', Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_mul (by norm_num) hs0.ne',
    Real.logb_self_eq_one (by norm_num), h4] at h3
  have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hgs
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h5
  have hls : Real.logb 2 (s:ℝ) ≤ T :=
    Real.logb_le_logb_of_le (by norm_num) hs0 (by linarith)
  have hls2 : T/2 ≤ Real.logb 2 (s:ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (by nlinarith : (s:ℝ)+2 ≤ (s:ℝ)^2)
    rw [Real.logb_pow] at this
    push_cast at this
    change T ≤ _ at this
    linarith
  have hJT : (J:ℝ) ≤ T := by
    have h6 : ((p:ℝ)^J) ≤ s := by exact_mod_cast hJ1.trans (Nat.div_le_self s M)
    have h7 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h6
    rw [Real.logb_pow] at h7
    have : (J:ℝ) * 1 ≤ J * Real.logb 2 p := mul_le_mul_of_nonneg_left hlp1 (by positivity)
    linarith
  refine excess_bound (k := k) (d := d) (u := u) (J := J) (lp := Real.logb 2 p)
    (ls := Real.logb 2 s) (lM := Real.logb 2 M) (lB := Real.logb 2 B) (T := T)
    (Λ := Real.logb 2 (2*T)) (M := M) (θ := 1/T) (A := A) (c := c)
    (by positivity) (by exact_mod_cast hmax) ha (by positivity) (by exact_mod_cast hdk)
    hT0 hΛ hlp.le (Real.logb_nonneg (by norm_num) hM1') ?_ (by positivity)
    (by rw [div_le_one hT0]; linarith) ?_ ?_ ?_ ?_ (by positivity) ?_ (hsmall s (by omega))
  · have h6 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hMc
    have h7 : Real.logb 2 (2*T^4) ≤ 4 * Real.logb 2 (2*T) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (by nlinarith [pow_pos hT0 3, pow_pos hT0 4] : 2*T^4 ≤ (2*T)^4)
      rw [Real.logb_pow] at this
      exact_mod_cast this
    rw [Real.logb_pow] at h6
    calc _ ≤ _ := h6
      _ ≤ c * (4 * Real.logb 2 (2*T)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring
  · rw [one_div, inv_mul_le_iff₀ hT0]; linarith
  · have h6 : s ≤ M * p^(J+1) := by
      have h7 := Nat.lt_mul_div_succ s (by omega : 0 < M)
      exact h7.le.trans (Nat.mul_le_mul_left _ hJ2)
    have h8 : (s:ℝ) ≤ M * (p:ℝ)^(J+1) := by exact_mod_cast h6
    have h9 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hs0 h8
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h9
    push_cast at h9
    linarith
  · refine le_trans ?_ hmin
    rw [le_div_iff₀ hT0]
    calc 8*(M:ℝ)*J*T ≤ 8*M*T*T := by gcongr
      _ ≤ s := by linarith
  · calc α * (T/2) ≤ α * Real.logb 2 s := mul_le_mul_of_nonneg_left hls2 ha.le
      _ = Real.logb 2 ((s:ℝ)^α) := (Real.logb_rpow_eq_mul_logb_of_pos hs0).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) hsω (Nat.le_ceil _)
  · linarith

end FiniteMath.SymmWeight.Sharp
