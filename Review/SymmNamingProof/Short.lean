module

public import Review.SymmNamingProof.Growth

@[expose] public section

/-! # Short equations cut out a space of small excess (display `qr-small-excess`)

Integer growth and the weak box inequality give `u_B = O(s ω_s)` for `B = ⌈s^ω_s⌉`. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module FiniteMath.SymmCount Filter
open scoped Classical Pointwise

variable {s d : ℕ}

/-- Powers of `T_s` are smaller than `s`. -/
theorem scale_small (A : ℝ) (n : ℕ) : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → A * bigT s ^ n ≤ s := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set ε : ℝ := Real.log 2 ^ n / (2 * (|A| + 1))
  have hε : 0 < ε := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := n)).bound hε
  obtain ⟨x₀, hx⟩ := eventually_atTop.mp h1
  refine ⟨max 2 ⌈x₀⌉₊, fun s hs => ?_⟩
  have hs2 : (2:ℝ) ≤ s := by exact_mod_cast (le_max_left _ _).trans hs
  have hs3 : x₀ ≤ (s:ℝ) + 2 := by
    have : (⌈x₀⌉₊ : ℝ) ≤ s := by exact_mod_cast (le_max_right _ _).trans hs
    linarith [Nat.le_ceil x₀]
  have h2 := hx _ hs3
  have h3 : 0 ≤ Real.log ((s:ℝ)+2) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by positivity)] at h2
  unfold bigT Real.logb
  rw [div_pow]
  calc A * (Real.log ((s:ℝ)+2)^n / Real.log 2 ^ n)
      ≤ (|A|+1) * (Real.log ((s:ℝ)+2)^n / Real.log 2 ^ n) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (by positivity)
    _ ≤ (|A|+1) * (ε * ((s:ℝ)+2) / Real.log 2 ^ n) := by gcongr
    _ = ((s:ℝ)+2)/2 := by simp only [ε]; field_simp
    _ ≤ s := by linarith

theorem dim_le_diffSpan {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y) :
    d ≤ finrank ℚ (diffSpan (toRat Y)) := by
  have hmem : ∀ k, (fun i => (vecs e k i : ℚ)) ∈ diffSpan (toRat Y) := by
    intro k
    have : ∀ v ∈ diffLattice Y, (fun i => (v i : ℚ)) ∈ diffSpan (toRat Y) := by
      intro v hv
      unfold diffLattice at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        refine Submodule.subset_span ⟨fun i => (a i : ℚ), ?_, fun i => (b i : ℚ), ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha))
        · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hb))
        · funext i; simp
      | zero => convert Submodule.zero_mem _ using 1
      | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy using 1; funext k; simp
      | smul c x _ hx => convert Submodule.smul_mem _ (c:ℚ) hx using 1; funext k; simp
    exact this _ (e (Pi.single k 1)).2
  have h1 : LinearIndependent ℚ fun k => (⟨_, hmem k⟩ : diffSpan (toRat Y)) :=
    LinearIndependent.of_comp (diffSpan (toRat Y)).subtype (vecs_liQ e)
  simpa using h1.fintype_card_le_finrank

/-- The arithmetic at the end. -/
theorem excess_arith {s d u J lp ls lM lB T Λ ω M θ c : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hds : d ≤ s)
    (hT : 0 < T) (hω : 0 < ω) (hωT : ω^2 * T = Λ) (hΛ : 1 ≤ Λ) (hlp : 0 ≤ lp)
    (hlM0 : 0 ≤ lM) (hlM : lM ≤ 3*c*Λ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hθ : θ * ls ≤ 1)
    (hJ : ls ≤ J * lp + lM + lp) (hMJ : 8*M*J ≤ s) (hlB : ω * (T/2) ≤ lB) (hu : 0 ≤ u)
    (hmain : u * lB + J * ((1-θ) * (d*lp) - 8*M) ≤ 2*s + d*(1+ls)) :
    u ≤ (2*(5+lp+3*c)) * (s*ω) := by
  have a1 : (1-θ) * d * ls ≤ (1-θ) * d * (J*lp + lM + lp) :=
    mul_le_mul_of_nonneg_left hJ (mul_nonneg (by linarith) hd)
  have a2 : 0 ≤ θ * d * (lM + lp) := by positivity
  have a3 : d * (θ*ls) ≤ d * 1 := mul_le_mul_of_nonneg_left hθ hd
  have b1 : u * lB ≤ 3*s + 2*d + d*(lM+lp) := by nlinarith
  have b2 : d*(lM+lp) ≤ s*(lM+lp) := mul_le_mul_of_nonneg_right hds (by linarith)
  have b3 : s * lM ≤ s * (3*c*Λ) := mul_le_mul_of_nonneg_left hlM hs
  have b4 : 0 ≤ s * (5+lp) * (Λ - 1) := mul_nonneg (mul_nonneg hs (by linarith)) (by linarith)
  have b5 : u * lB ≤ s * (5+lp+3*c) * Λ := by nlinarith
  have b6 : u * (ω*(T/2)) ≤ u * lB := mul_le_mul_of_nonneg_left hlB hu
  have b7 : u * (ω*(T/2)) ≤ (2*(5+lp+3*c)) * (s*ω) * (ω*(T/2)) := by
    calc _ ≤ _ := b6.trans b5
      _ = _ := by rw [← hωT]; ring
  exact le_of_mul_le_mul_right b7 (by positivity)

variable {p : ℕ} [Fact p.Prime]

/-- Input 2 of the naming theorem. -/
theorem short_input (C : ℕ) (hFR : FreimanRuzsa p C) : ShortInput p := by
  obtain ⟨c, hc⟩ := growth (p := p) C hFR
  have hp2 := (Fact.out : p.Prime).two_le
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlp : 0 < Real.logb 2 (p:ℝ) := Real.logb_pos (by norm_num) hp1
  have hlp1 : 1 ≤ Real.logb 2 (p:ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by exact_mod_cast hp2 : (2:ℝ) ≤ p)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  obtain ⟨s₁, hs₁⟩ := scale_small (8 * 2^c) (3*c+1)
  refine ⟨2*(5 + Real.logb 2 p + 3*c), max 2 s₁, by positivity, fun s hs Y hY hYne hsp => ?_⟩
  obtain ⟨y₀, h0⟩ := hYne
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs2' : (2:ℝ) ≤ s := by exact_mod_cast hs2
  have hbig := hs₁ s ((le_max_right _ _).trans hs)
  set T := bigT s
  have hT : 2 ≤ T := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by linarith : (2:ℝ)^(2:ℝ) ≤ (s:ℝ) + 2)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hT0 : 0 < T := by linarith
  obtain ⟨M, hM1, hMc, hgr⟩ := hc (T^2) (1/T) (by nlinarith) (by positivity)
    (by rw [div_lt_one hT0]; linarith)
  have eK : 2 * T^2 / (1/T) = 2*T^3 := by field_simp
  rw [eK] at hMc
  have hMT : 8 * (M:ℝ) * T ≤ s := by
    calc 8 * (M:ℝ) * T ≤ 8 * (2*T^3)^c * T := by gcongr
      _ = 8 * 2^c * T^(3*c+1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ s := hbig
  have hM1' : (1:ℝ) ≤ M := by exact_mod_cast hM1
  have hMs : M ≤ s := by
    have : (M:ℝ) ≤ s := by nlinarith
    exact_mod_cast this
  -- coordinates
  let e := frame Y
  set d := latDim Y
  obtain ⟨z, hz⟩ := exists_coords e h0
  have hds : d ≤ s := latDim_le Y
  -- digits
  set N := s / M
  have hN1 : 1 ≤ N := (Nat.one_le_div_iff (by omega)).mpr hMs
  set J := Nat.log p N
  have hJ1 : p^J ≤ N := Nat.pow_log_le_self p (by omega)
  have hJ2 : N < p^(J+1) := Nat.lt_pow_succ_log_self (by omega) N
  have hgs := hgr d (Y.image z) (coordLaw p Y z) (coordLaw_isLaw ⟨y₀, h0⟩ z)
    (coordLaw_spread e hz (hsp y₀ h0)) (coordLaw_support z) J
  set m := geo p M J
  have hm : m ≤ s := by
    have h1 := geo_le (p := p) M J
    calc m ≤ M * p^J := by omega
      _ ≤ M * N := Nat.mul_le_mul_left _ hJ1
      _ ≤ s := Nat.mul_div_le s M
  set ω := smallω s
  set B := ⌈(s:ℝ)^ω⌉₊
  have hsω : (0:ℝ) < (s:ℝ)^ω := Real.rpow_pos_of_pos (by linarith) _
  have hB : 1 ≤ B := Nat.ceil_pos.mpr hsω
  have hbox := weak_box hY e h0 hz m hB
  set u := excess B (toRat Y)
  set D := finrank ℚ (shortSpan B (toRat Y))
  have hu : u ≤ s - D - d := by
    have := dim_le_diffSpan e
    change s - finrank ℚ (diffSpan (toRat Y)) - D ≤ _
    omega
  have hΛ : 1 ≤ Real.logb 2 (2*T) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by linarith : (2:ℝ) ≤ 2*T)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  rcases Nat.eq_zero_or_pos u with hu0 | hu0
  · rw [hu0]; push_cast; positivity
  -- the box inequality for `u`
  have hS : 0 < (sums m (Y.image z)).card := by
    have : (0:ℝ) < (sums m (Y.image z)).card := lt_of_lt_of_le (by positivity) hgs
    exact_mod_cast this
  have h1 : B^u * (sums m (Y.image z)).card ≤ 4^s * (2*s)^d := by
    have h2 : B^d * (B^u * (sums m (Y.image z)).card) ≤ B^d * (4^s * (2*s)^d) := by
      calc _ = B^(d+u) * (sums m (Y.image z)).card := by rw [pow_add]; ring
        _ ≤ B^(s-D) * (sums m (Y.image z)).card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB (by omega))
        _ ≤ 4^s * B^d * (m+d)^d := hbox
        _ ≤ 4^s * B^d * (2*s)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) d)
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hs0 : (0:ℝ) < s := by linarith
  have h1' : (B:ℝ)^u * (sums m (Y.image z)).card ≤ 4^s * (2*s)^d := by exact_mod_cast h1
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
  refine excess_arith (d := d) (J := J) (lp := Real.logb 2 p) (ls := Real.logb 2 s)
    (lM := Real.logb 2 M) (lB := Real.logb 2 B) (T := T) (Λ := Real.logb 2 (2*T)) (M := M)
    (θ := 1/T) hs0.le (by positivity) (by exact_mod_cast hds) hT0 hω ?_ hΛ hlp.le
    (Real.logb_nonneg (by norm_num) hM1') ?_ (by positivity)
    (by rw [div_le_one hT0]; linarith) ?_ ?_ ?_ ?_ (by positivity) ?_
  · change (Real.sqrt (Real.logb 2 (2*T) / T))^2 * T = _
    rw [Real.sq_sqrt (by positivity)]; field_simp
  · have h6 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hMc
    have h7 : Real.logb 2 (2*T^3) ≤ 3 * Real.logb 2 (2*T) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (by nlinarith [pow_pos hT0 3] : 2*T^3 ≤ (2*T)^3)
      rw [Real.logb_pow] at this
      exact_mod_cast this
    rw [Real.logb_pow] at h6
    calc _ ≤ _ := h6
      _ ≤ c * (3 * Real.logb 2 (2*T)) := mul_le_mul_of_nonneg_left h7 (by positivity)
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
  · calc 8*(M:ℝ)*J ≤ 8*M*T := by gcongr
      _ ≤ s := hMT
  · calc ω * (T/2) ≤ ω * Real.logb 2 s := mul_le_mul_of_nonneg_left hls2 hω.le
      _ = Real.logb 2 ((s:ℝ)^ω) := (Real.logb_rpow_eq_mul_logb_of_pos hs0).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) hsω (Nat.le_ceil _)
  · linarith

end FiniteMath.SymmNaming
