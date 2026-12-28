module

public import Review.CubeSectionRateProof.Budget
public import Review.CubeSectionRateProof.Normal

@[expose] public section
/-! # Choice of the scales -/

noncomputable section
namespace CubeRate
open Finset Filter
open scoped Classical Topology

/-- What must hold for `k`, with `x = k^(1/100)`. -/
structure Large (C : ℝ) (R n₁ μ k : ℕ) (x : ℝ) : Prop where
  hk : (k:ℝ) = x^100
  hx : 10^6 ≤ x
  hL : (C + 2*μ + R + n₁ + 60) * Real.logb 2 k ≤ x
  hL1 : 1 ≤ Real.logb 2 k
  hμ : (2:ℝ)^μ ≤ x

lemma large_eventually (C : ℝ) (R n₁ μ : ℕ) :
    ∀ᶠ k : ℕ in atTop, Large C R n₁ μ k ((k:ℝ)^(1/100:ℝ)) := by
  have h1 : Tendsto (fun k : ℕ => (k:ℝ)^(1/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ k : ℕ in atTop, (C + 2*μ + R + n₁ + 60) * Real.logb 2 k ≤ (k:ℝ)^(1/100:ℝ) := by
    have h3 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h4 := (h3.const_mul_left ((C + 2*μ + R + n₁ + 60) / Real.log 2)).bound (show (0:ℝ) < 1 by norm_num)
    filter_upwards [h4] with k hk
    simp only [Function.comp, one_mul, Real.norm_eq_abs] at hk
    have h5 : (0:ℝ) ≤ (k:ℝ)^(1/100:ℝ) := by positivity
    rw [abs_of_nonneg h5] at hk
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hk)
    unfold Real.logb; ring
  filter_upwards [h1.eventually_ge_atTop (10^6), h1.eventually_ge_atTop (2^μ), h2,
    eventually_ge_atTop 2] with k a1 a2 a3 a4
  refine ⟨?_, a1, a3, ?_, a2⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  · rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast a4

lemma le_two_rpow {z : ℝ} (hz : 0 ≤ z) : z ≤ (2:ℝ)^z := by
  have h1 := Nat.lt_floor_add_one z
  have h2 : ⌊z⌋₊ + 1 ≤ 2^⌊z⌋₊ := Nat.lt_two_pow_self
  have h3 : ((⌊z⌋₊:ℝ)) + 1 ≤ 2^⌊z⌋₊ := by exact_mod_cast h2
  have h4 : (2:ℝ)^⌊z⌋₊ ≤ (2:ℝ)^z := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hz)
  linarith

set_option maxHeartbeats 2000000 in
/-- The parameters satisfy the size conditions. -/
theorem make_par {C : ℝ} {R n₁ μ k s h r n d i : ℕ} {x p : ℝ} (hC : 0 < C) (hμ0 : 160000 ≤ μ)
    (hLa : Large C R n₁ μ k x) (hs : s ≤ 39) (hhn : h + n = k + s)
    (hh : (h:ℝ) ≤ C * x^10 * Real.logb 2 k) (hr : (r:ℝ) ≤ 4 * Real.logb 2 k) (hdn : d ≤ n)
    (hi : i < 10) (hp : 0 < p) (hp3 : p^3 = x^150 * (3/4)^r / 8^μ)
    (hd : (d:ℝ) ≤ (max n₁ ⌈x^25⌉₊ : ℕ) + 2*p^2) :
    Par x ((2:ℝ)^(((μ:ℝ) + r : ℝ)/8000)) p k h r n d
      (gg (max n₁ ⌈x^25⌉₊) R ⌈2 * Real.logb 2 k⌉₊) (max n₁ ⌈x^25⌉₊) ⌈2 * Real.logb 2 k⌉₊ R (k^2)
      ((μ + r)/1000) i (k / 2^(i*((μ + r)/1000))) (k / 2^((i+1)*((μ + r)/1000)))
      ((r+1)/10) μ := by
  obtain ⟨hk, hx, hL, hL1, hμ⟩ := hLa
  set L := Real.logb 2 k with hLdef
  have hx1 : (1:ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0:ℝ) < x := by linarith
  have hk0 : (0:ℝ) < k := by rw [hk]; positivity
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hμ0' : (160000:ℝ) ≤ μ := by exact_mod_cast hμ0
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hn0 : (0:ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hL0 : 0 < L := by linarith
  push_cast at hL
  have hLe : ∀ c : ℝ, c ≤ C + 2*μ + R + n₁ + 60 → c * L ≤ x := fun c hc =>
    (mul_le_mul_of_nonneg_right hc hL0.le).trans hL
  have h2L : (2:ℝ)^L = k := Real.rpow_logb (by norm_num) (by norm_num) hk0
  have hlogk : Real.log k ≤ L := by
    have h1 : Real.log k = L * Real.log 2 := by
      rw [hLdef, Real.logb]; field_simp
    rw [h1]
    have := Real.log_two_lt_d9
    nlinarith
  have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
  have hkbig : (100:ℝ) ≤ k := by
    rw [hk]
    calc (100:ℝ) ≤ x := le_trans (by norm_num) hx
      _ ≤ x^100 := le_self_pow₀ hx1 (by norm_num)
  have hkbig' : 100 ≤ k := by exact_mod_cast hkbig
  have hn1x : (n₁:ℝ) ≤ x := by
    have := hLe n₁ (by linarith)
    nlinarith
  have hRx : (R:ℝ) ≤ x := by
    have := hLe R (by linarith)
    nlinarith
  have hxp : ∀ {a b : ℕ}, a ≤ b → x^a ≤ x^b := fun h => pow_le_pow_right₀ hx1 h
  have hG : ((max n₁ ⌈x^25⌉₊ : ℕ):ℝ) ≤ 2*x^25 := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · have := hxp (show 1 ≤ 25 by norm_num); rw [pow_one] at this
      linarith [show 0 ≤ x^25 by positivity]
    · have := Nat.ceil_lt_add_one (show 0 ≤ x^25 by positivity)
      linarith [one_le_pow₀ hx1 (n := 25)]
  have ht : (⌈2*L⌉₊:ℝ) ≤ x := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2*L by positivity)
    have h2 := hLe 3 (by linarith)
    linarith
  have hh1 : (h:ℝ) + 1 ≤ x^11 := by
    have h1 := hLe (C+1) (by linarith)
    have h2 : 1 ≤ x^10 * L := by nlinarith [one_le_pow₀ hx1 (n := 10)]
    calc (h:ℝ) + 1 ≤ C*x^10*L + x^10*L := by linarith
      _ = x^10 * ((C+1)*L) := by ring
      _ ≤ x^10 * x := by gcongr
      _ = _ := by ring
  set z : ℝ := ((μ:ℝ) + r : ℝ)/8000 with hz
  have hz0 : 0 ≤ z := by positivity
  set y : ℝ := (2:ℝ)^z with hy
  have hy0 : 0 < y := by positivity
  have hzy : z ≤ y := le_two_rpow hz0
  have hz8 : (μ:ℝ) + r = 8000*z := by rw [hz]; push_cast; ring
  have hypow : ∀ m : ℕ, y^(8000*m) = 2^((μ+r)*m) := by
    intro m
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1
    push_cast; rw [hz]; push_cast; ring
  have hy1 : 10^6 ≤ y := by
    have h1 : (20:ℝ) ≤ z := by linarith
    calc (10:ℝ)^6 ≤ 2^(20:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hy1' : 1 ≤ y := le_trans (by norm_num) hy1
  have h2r : (2:ℝ)^r ≤ k^4 := by
    calc (2:ℝ)^r = 2^(r:ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ 2^(L*4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_mul (by norm_num), h2L]; norm_num
  have h2μr : (2:ℝ)^(μ+r) ≤ x^401 := by
    rw [pow_add]
    calc (2:ℝ)^μ * 2^r ≤ x * (x^100)^4 := by rw [← hk]; gcongr
      _ = _ := by ring
  have hbl : (μ+r)/1000*1000 ≤ μ+r := Nat.div_mul_le_self _ _
  have hbu : μ + r < (μ+r)/1000*1000 + 1000 := by omega
  set b := (μ+r)/1000 with hb
  have hblr : (b:ℝ) ≤ 8*z := by
    have : ((b*1000 : ℕ):ℝ) ≤ ((μ+r : ℕ):ℝ) := by exact_mod_cast hbl
    push_cast at this; linarith
  have hbur : 8*z ≤ b + 1 := by
    have : ((μ+r : ℕ):ℝ) ≤ ((b*1000+1000 : ℕ):ℝ) := by exact_mod_cast hbu.le
    push_cast at this; linarith
  have hy8 : y^8 = (2:ℝ)^(8*z) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hhk : (h:ℝ) + 1 ≤ k := hh1.trans (by rw [hk]; exact hxp (by norm_num))
  have hhk' : h + 1 ≤ k := by exact_mod_cast hhk
  have hn2 : n ≤ 2*k := by omega
  have hgcast : (gg (max n₁ ⌈x^25⌉₊) R ⌈2*L⌉₊ : ℝ) = (max n₁ ⌈x^25⌉₊ : ℕ) + R*⌈2*L⌉₊ := by
    rw [gg_eq]; push_cast; ring
  exact
  { hk := hk
    hx := hx
    hh := hh1
    hr := by have := hLe 5 (by linarith); linarith
    hg := by
      rw [hgcast]
      have h1 : (R:ℝ)*⌈2*L⌉₊ ≤ x*x := by gcongr
      have h2 : x*x ≤ x^25 := by rw [← sq]; exact hxp (by norm_num)
      have h3 : x^11 ≤ x^25 := hxp (by norm_num)
      have h4 : 4*x^25 ≤ x^26 := by
        calc 4*x^25 ≤ x*x^25 := by gcongr; linarith
          _ = _ := by ring
      linarith
    hG := hG
    ht := ht
    hR := hRx
    hl1 := by
      have h1 : 2*((n:ℝ)*((k^2 : ℕ):ℝ)) + 1 ≤ 5*k^3 := by
        have : (n:ℝ) ≤ 2*k := by exact_mod_cast hn2
        push_cast
        have h2 : (n:ℝ)*k^2 ≤ 2*k*k^2 := by gcongr
        have h3 : (1:ℝ) ≤ k^3 := one_le_pow₀ (by linarith)
        nlinarith
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have e1 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)]
      have := hLe 7 (by linarith)
      push_cast; linarith
    hl2 := by
      have h1 : ((k^2 : ℕ):ℝ) + 1 ≤ 2*k^2 := by
        push_cast
        have h3 : (1:ℝ) ≤ k^2 := one_le_pow₀ (by linarith)
        linarith
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have e1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
      have := hLe 3 (by linarith)
      push_cast; linarith
    hμ := by
      have := hLe (2 + 2*μ + 4) (by linarith)
      push_cast; nlinarith
    hy := hy1
    hry := by linarith
    hμy := by push_cast; linarith
    hb1 := by
      rw [hy8, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hblr
    hb2 := by
      rw [hy8, show (2:ℝ)*2^b = 2^(b+1) by rw [pow_succ]; ring, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hbur)
    hp := hp
    hpy := by
      refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) hk0.le ?_
      calc (p^2*y^2000)^12 = (p^3)^8 * y^(8000*3) := by ring
        _ = (x^150 * (3/4)^r / 8^μ)^8 * 2^((μ+r)*3) := by rw [hp3, hypow]
        _ = x^1200 * (((3/4)^8*8)^r) * (8^μ/(8^μ)^8) := by
            rw [pow_mul, pow_add, mul_pow ((2:ℝ)^μ), ← pow_mul 2 μ 3, mul_comm μ 3, pow_mul 2 3 μ,
              ← pow_mul 2 r 3, mul_comm r 3, pow_mul 2 3 r, mul_pow ((3/4:ℝ)^8), ← pow_mul (3/4:ℝ) 8 r,
              mul_comm 8 r, pow_mul (3/4:ℝ) r 8]
            generalize (3/4:ℝ)^r = w
            have e : ((2:ℝ)^3) = 8 := by norm_num
            rw [e]
            generalize (8:ℝ)^r = v
            have hE : (0:ℝ) < 8^μ := by positivity
            generalize (8:ℝ)^μ = E at hE ⊢
            field_simp
        _ ≤ x^1200 * 1 * 1 := by
            have h1 : (((3/4:ℝ)^8*8)^r) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            have hE : (1:ℝ) ≤ 8^μ := one_le_pow₀ (by norm_num)
            have h2 : (8:ℝ)^μ/(8^μ)^8 ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact le_self_pow₀ hE (by norm_num)
            gcongr
        _ = _ := by rw [hk]; ring
    hkp := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have hE : (0:ℝ) < 8^μ := by positivity
      have h1 : (p^2 * 2^(2*μ+r))^3 = (p^3)^2 * ((8^μ)^2 * 8^r) := by
        have e1 : (2:ℝ)^(2*μ+r) = (2^μ)^2*2^r := by rw [pow_add, mul_comm 2 μ, pow_mul]
        have e2 : ∀ m : ℕ, (8:ℝ)^m = (2^m)^3 := by
          intro m
          rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2, e2]
        ring
      rw [h1, hp3, hk]
      have h2 : (x^150 * (3/4)^r / 8^μ)^2 * ((8^μ)^2*8^r) = x^300 * ((3/4)^2*8)^r := by
        rw [mul_pow ((3/4:ℝ)^2), ← pow_mul (3/4:ℝ) 2 r, mul_comm 2 r, pow_mul (3/4:ℝ) r 2]
        generalize (8:ℝ)^μ = E at hE ⊢
        field_simp
      rw [h2]
      have h3 : (1:ℝ) ≤ ((3/4)^2*8)^r := one_le_pow₀ (by norm_num)
      calc (x^100)^3 = x^300 * 1 := by ring
        _ ≤ _ := by gcongr
    hΔ := by omega
    hΔy := by
      refine le_of_pow_le_pow_left₀ (n := 50) (by norm_num) (by positivity) ?_
      have h1 : 50*((r+1)/10) ≤ 5*(r+1) := by omega
      calc ((3:ℝ)^((r+1)/10))^50 = 3^(50*((r+1)/10)) := by rw [← pow_mul, mul_comm]
        _ ≤ 3^(5*(r+1)) := pow_le_pow_right₀ (by norm_num) h1
        _ = 243^(r+1) := by rw [pow_mul]; norm_num
        _ ≤ 256^(r+1) := by gcongr; norm_num
        _ = 2^(8*(r+1)) := by rw [pow_mul]; norm_num
        _ ≤ 2^(50 + (μ+r)*8) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2^50 * y^(8000*8) := by rw [hypow, pow_add]
        _ = _ := by rw [mul_pow, ← pow_mul]
    hyx := by
      refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) ?_
      calc (y^1280)^25 = y^(8000*4) := by rw [← pow_mul]
        _ = (2^(μ+r))^4 := by rw [hypow, pow_mul]
        _ ≤ (x^401)^4 := by gcongr
        _ = x^1604 := by rw [← pow_mul]
        _ ≤ x^1625 := hxp (by norm_num)
        _ = _ := by rw [← pow_mul]
    hi := hi
    hQ := rfl
    hq := rfl
    hbx := by
      refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) ?_
      calc ((2:ℝ)^(10*b))^100 = 2^(b*1000) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2^(μ+r) := pow_le_pow_right₀ (by norm_num) hbl
        _ ≤ x^401 := h2μr
        _ ≤ x^500 := hxp (by norm_num)
        _ = _ := by rw [← pow_mul]
    hd := hd
    hd2 := hdn.trans hn2
    hn := hn2
    hn1 := by omega }

end CubeRate
