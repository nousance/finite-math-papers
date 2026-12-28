module

public import Review.CubeSectionRateProof.Local
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
/-! # The length of a description -/

noncomputable section
namespace CubeRate
open Finset
open scoped Classical

/-- A binomial coefficient with a real bound `D` for the lower index. -/
lemma choose_real {m j : ℕ} {N D : ℝ} (hD : 0 < D) (hj : (j:ℝ) ≤ D) (hm : (m:ℝ) ≤ N) (hDN : D ≤ N) :
    (m.choose j : ℝ) ≤ Real.exp (D * (1 + Real.log (N/D))) := by
  have h1 : (m.choose j : ℝ) ≤ (m:ℝ)^j / j.factorial := Nat.choose_le_pow_div j m
  have hN : 0 < N := hD.trans_le hDN
  have h2 : (m:ℝ)^j / j.factorial ≤ (N/D)^j * (D^j / j.factorial) := by
    rw [← mul_div_assoc, ← mul_pow]
    gcongr
    refine hm.trans (le_of_eq ?_)
    field_simp
  have h3 : D^j / (j.factorial:ℝ) ≤ Real.exp D := Real.pow_div_factorial_le_exp _ hD.le j
  have h0 : 1 ≤ N/D := (one_le_div hD).mpr hDN
  have h4 : (N/D)^j ≤ Real.exp (D * Real.log (N/D)) := by
    rw [← Real.exp_log (show 0 < (N/D)^j by positivity), Real.log_pow]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hj (Real.log_nonneg h0)
  calc _ ≤ Real.exp (D * Real.log (N/D)) * Real.exp D :=
        (h1.trans h2).trans (mul_le_mul h4 h3 (by positivity) (by positivity))
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The sizes of all parameters, in terms of `x = k^(1/100)` and `y = 2^((μ+r)/8000)`. -/
structure Par (x y p : ℝ) (k h r n d g G₀ t R E b i Q q Δ μ : ℕ) : Prop where
  hk : (k:ℝ) = x^100
  hx : 10^6 ≤ x
  hh : (h:ℝ) + 1 ≤ x^11
  hr : (r:ℝ) + 1 ≤ x
  hg : (g:ℝ) + (h + 1) ≤ x^26
  hG : (G₀:ℝ) ≤ 2*x^25
  ht : (t:ℝ) ≤ x
  hR : (R:ℝ) ≤ x
  hl1 : Real.log (2*(n*E)+1) ≤ x
  hl2 : Real.log (E+1) ≤ x
  hμ : 2 + 2*(μ:ℝ) + r ≤ x
  hy : 10^6 ≤ y
  hry : (r:ℝ) + 1 ≤ 8001*y
  hμy : 2 + 2*(μ:ℝ) + r ≤ 16002*y
  hb1 : (2:ℝ)^b ≤ y^8
  hb2 : y^8 ≤ 2*2^b
  hp : 0 < p
  hpy : p^2 * y^2000 ≤ k
  hkp : (k:ℝ) ≤ p^2 * 2^(2*μ+r)
  hΔ : Δ ≤ r + 1
  hΔy : (3:ℝ)^Δ ≤ 2*y^1280
  hyx : y^1280 ≤ x^65
  hi : i < 10
  hQ : Q = k / 2^(i*b)
  hq : q = k / 2^((i+1)*b)
  hbx : (2:ℝ)^(10*b) ≤ x^5
  hd : (d:ℝ) ≤ G₀ + 2*p^2
  hd2 : d ≤ 2*k
  hn : n ≤ 2*k
  hn1 : 1 ≤ n

variable {x y p : ℝ} {k h r n d g G₀ t R E b i Q q Δ μ : ℕ}

lemma half_floor {k m : ℕ} (hm : 0 < m) (h : m ≤ k) : (k:ℝ) ≤ 2 * m * ((k/m : ℕ):ℝ) := by
  have h1 : 1 ≤ k/m := (Nat.one_le_div_iff hm).mpr h
  have h2 : k < m * (k/m) + m := by
    have := Nat.div_add_mod k m
    have := Nat.mod_lt k hm
    omega
  have h3 : k ≤ 2*m*(k/m) := by nlinarith
  exact_mod_cast h3

namespace Par

lemma x1 (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : 1 ≤ x := le_trans (by norm_num) H.hx
lemma y1 (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : 1 ≤ y := le_trans (by norm_num) H.hy

lemma pow_le (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) {j : ℕ} (hj : j ≤ 10*b) :
    ((2^j : ℕ):ℝ) ≤ x^5 := by
  push_cast
  exact (pow_le_pow_right₀ (by norm_num) hj).trans H.hbx

lemma pow_le_k (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) {j : ℕ} (hj : j ≤ 10*b) : 2^j ≤ k := by
  have h1 := H.pow_le hj
  have h2 : x^5 ≤ x^100 := pow_le_pow_right₀ H.x1 (by norm_num)
  rw [← H.hk] at h2
  exact_mod_cast h1.trans h2

lemma floor_ge (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) {j : ℕ} (hj : j ≤ 10*b) :
    x^94 ≤ ((k/2^j : ℕ):ℝ) := by
  have h1 := half_floor (Nat.two_pow_pos j) (H.pow_le_k hj)
  have h2 := H.pow_le hj
  have hx := H.x1
  have hx0 : 0 < x := by linarith
  rw [H.hk] at h1
  have h3 : x^100 ≤ 2*x^5*((k/2^j : ℕ):ℝ) := h1.trans (by gcongr)
  have h4 : 2*x^5*x^94 ≤ 2*x^5*((k/2^j : ℕ):ℝ) := by
    refine le_trans ?_ h3
    have : x^100 = x * x^5*x^94 := by ring
    rw [this]
    have : (2:ℝ) ≤ x := le_trans (by norm_num) H.hx
    gcongr
  exact le_of_mul_le_mul_left h4 (by positivity)

lemma Q_ge (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : x^94 ≤ (Q:ℝ) := by
  rw [H.hQ]; exact H.floor_ge (Nat.mul_le_mul_right _ H.hi.le)

lemma q_ge (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : x^94 ≤ (q:ℝ) := by
  rw [H.hq]; exact H.floor_ge (Nat.mul_le_mul_right _ H.hi)

lemma k_le_Q (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : (k:ℝ) ≤ 2*y^72*Q := by
  have hj : i*b ≤ 10*b := Nat.mul_le_mul_right _ H.hi.le
  have h1 := half_floor (Nat.two_pow_pos (i*b)) (H.pow_le_k hj)
  rw [← H.hQ] at h1
  refine h1.trans ?_
  have h2 : ((2^(i*b) : ℕ):ℝ) ≤ y^72 := by
    push_cast
    calc (2:ℝ)^(i*b) ≤ 2^(9*b) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by have := H.hi; omega))
      _ = (2^b)^9 := by rw [← pow_mul, mul_comm]
      _ ≤ (y^8)^9 := pow_le_pow_left₀ (by positivity) H.hb1 9
      _ = _ := by rw [← pow_mul]
  gcongr

lemma k_le_q (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : (k:ℝ) ≤ 2*y^80*q := by
  have hj : (i+1)*b ≤ 10*b := Nat.mul_le_mul_right _ H.hi
  have h1 := half_floor (Nat.two_pow_pos ((i+1)*b)) (H.pow_le_k hj)
  rw [← H.hq] at h1
  refine h1.trans ?_
  have h2 : ((2^((i+1)*b) : ℕ):ℝ) ≤ y^80 := by
    push_cast
    calc (2:ℝ)^((i+1)*b) ≤ 2^(10*b) := pow_le_pow_right₀ (by norm_num) hj
      _ = (2^b)^10 := by rw [← pow_mul, mul_comm]
      _ ≤ (y^8)^10 := pow_le_pow_left₀ (by positivity) H.hb1 10
      _ = _ := by rw [← pow_mul]
  gcongr

lemma q_le (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : (q:ℝ) * y^8 ≤ 2 * Q := by
  have h1 : q * 2^b ≤ Q := by
    rw [H.hq, H.hQ, add_mul, one_mul, pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have h2 : (q:ℝ) * 2^b ≤ Q := by exact_mod_cast h1
  have := H.hb2
  calc (q:ℝ) * y^8 ≤ q * (2*2^b) := by gcongr
    _ = 2 * (q * 2^b) := by ring
    _ ≤ _ := by linarith

/-- Any fixed power of `x` below 94 is negligible. -/
lemma small (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) {j : ℕ} (hj : j ≤ 93) :
    10^6 * x^j ≤ Q := by
  refine le_trans ?_ H.Q_ge
  have hx0 : 0 ≤ x := by linarith [H.x1]
  calc 10^6 * x^j ≤ x * x^93 := mul_le_mul H.hx (pow_le_pow_right₀ H.x1 hj) (by positivity) hx0
    _ = x^94 := by ring

lemma p2_le (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) : p^2 * y^1928 ≤ 2*Q := by
  have hy0 : 0 < y := by linarith [H.y1]
  have h1 := H.hpy.trans H.k_le_Q
  have h2 : y^72 * (p^2*y^1928) ≤ y^72 * (2*Q) := by
    calc _ = p^2 * y^2000 := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- The free counts. -/
lemma cost_free (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) :
    ((((d*3 + n).choose n)^(3^Δ) : ℕ) : ℝ) ≤ Real.exp (Q/20) := by
  have hx := H.x1
  have hy := H.y1
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hp := H.hp
  set D := 6*x^25 + 6*p^2 with hD
  have hDpos : 0 < D := by positivity
  have hpk : p^2 ≤ k := by
    refine le_trans ?_ H.hpy
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy)
  have hDk : D ≤ 12*k := by
    have : x^25 ≤ k := by rw [H.hk]; exact pow_le_pow_right₀ hx (by norm_num)
    linarith
  have h1 : (((d*3+n).choose n : ℕ):ℝ) ≤ Real.exp (D * (1 + Real.log (12*k/D))) := by
    have hsym : (d*3+n).choose n = (d*3+n).choose (d*3) :=
      (Nat.choose_symm_of_eq_add rfl).symm
    rw [hsym]
    refine choose_real hDpos ?_ ?_ hDk
    · push_cast; have := H.hd; have := H.hG; linarith
    · have h2 : ((d*3+n : ℕ):ℝ) ≤ ((2*k*3 + 2*k : ℕ):ℝ) := by
        exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right _ H.hd2) H.hn
      push_cast at h2 ⊢
      linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hlog : Real.log (12*k/D) ≤ 1 + 2*μ + r := by
    have h3 : 12*k/D ≤ 2^(1+2*μ+r) := by
      rw [div_le_iff₀ hDpos]
      have := H.hkp
      have h4 : (2:ℝ)^(1+2*μ+r) = 2*2^(2*μ+r) := by rw [show 1+2*μ+r = (2*μ+r)+1 by ring, pow_succ]; ring
      rw [h4]
      have h5 : (0:ℝ) ≤ 2^(2*μ+r) * (12*x^25) := by positivity
      calc 12*(k:ℝ) ≤ 12*(p^2*2^(2*μ+r)) := by linarith
        _ ≤ 2*2^(2*μ+r)*(6*x^25+6*p^2) := by linarith
    have h0 : (0:ℝ) < 12*k/D := by
      have : (0:ℝ) < k := by rw [H.hk]; positivity
      positivity
    refine (Real.log_le_log h0 h3).trans ?_
    rw [Real.log_pow]
    push_cast
    have := Real.log_two_lt_d9
    have h6 : (0:ℝ) ≤ 1 + 2*μ + r := by positivity
    nlinarith
  push_cast
  calc ((((d*3+n).choose n : ℕ):ℝ))^(3^Δ) ≤ (Real.exp (D * (1 + Real.log (12*k/D))))^(3^Δ) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp ((3:ℝ)^Δ * (D * (1 + Real.log (12*k/D)))) := by
        rw [← Real.exp_nat_mul]; push_cast; rfl
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hA : (3:ℝ)^Δ * (6*x^25 * (2+2*μ+r)) ≤ Q/40 := by
          have h7 := H.small (j := 91) (by norm_num)
          calc (3:ℝ)^Δ * (6*x^25 * (2+2*μ+r)) ≤ (2*x^65) * (6*x^25*x) := by
                have := H.hμ
                have := H.hΔy
                have := H.hyx
                gcongr
                linarith
            _ = 12 * x^91 := by ring
            _ ≤ _ := by nlinarith [pow_pos hx0 91]
        have hB : (3:ℝ)^Δ * (6*p^2 * (2+2*μ+r)) ≤ Q/40 := by
          have h8 : (3:ℝ)^Δ * (6*p^2 * (2+2*μ+r)) ≤ 192024 * (p^2*y^1281) := by
            calc _ ≤ (2*y^1280) * (6*p^2*(16002*y)) := by
                  have := H.hμy
                  have := H.hΔy
                  gcongr
              _ = _ := by ring
          have h9 : p^2*y^1281 * y^647 ≤ 2*Q := by
            refine le_trans (le_of_eq ?_) H.p2_le; ring
          have h10 : (10:ℝ)^12 ≤ y^647 := by
            calc (10:ℝ)^12 = (10^6)^2 := by norm_num
              _ ≤ y^2 := pow_le_pow_left₀ (by norm_num) H.hy 2
              _ ≤ y^647 := pow_le_pow_right₀ hy (by norm_num)
          have h11 : p^2*y^1281 * 10^12 ≤ 2*Q :=
            (mul_le_mul_of_nonneg_left h10 (by positivity)).trans h9
          have h12 : 0 ≤ p^2*y^1281 := by positivity
          linarith
        have h13 : D * (1 + Real.log (12*k/D)) ≤ D * (2+2*μ+r) :=
          mul_le_mul_of_nonneg_left (by linarith) hDpos.le
        calc (3:ℝ)^Δ * (D * (1 + Real.log (12*k/D))) ≤ (3:ℝ)^Δ * (D*(2+2*μ+r)) := by gcongr
          _ = (3:ℝ)^Δ * (6*x^25 * (2+2*μ+r)) + (3:ℝ)^Δ * (6*p^2 * (2+2*μ+r)) := by rw [hD]; ring
          _ ≤ _ := by linarith

/-- The marked bits. -/
lemma cost_marked (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) :
    (((d * (3^(r+1))^(r+1) + (r+1)*q).choose ((r+1)*q) : ℕ) : ℝ) ≤ Real.exp (Q/20) := by
  have hx := H.x1
  have hy := H.y1
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hq1 : (1:ℝ) ≤ q := le_trans (one_le_pow₀ hx) H.q_ge
  have hq0 : (0:ℝ) < q := by linarith
  set T : ℝ := ((r:ℝ)+1)*q with hT
  have hT0 : 0 < T := by positivity
  set β : ℝ := (3^(r+1))^(r+1) with hβ
  have hβ1 : 1 ≤ β := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h1 : (((d * (3^(r+1))^(r+1) + (r+1)*q).choose ((r+1)*q) : ℕ) : ℝ) ≤
      Real.exp (T * (1 + Real.log ((2*k*β + T)/T))) := by
    refine choose_real hT0 (by push_cast; exact le_rfl) ?_ ?_
    · push_cast
      have : (d:ℝ) ≤ 2*k := by exact_mod_cast H.hd2
      gcongr
    · have : (0:ℝ) ≤ 2*k*β := by positivity
      linarith
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have h2 : (2*k*β + T)/T ≤ 5*y^80*β := by
    rw [div_le_iff₀ hT0]
    have h3 := H.k_le_q
    have h4 : (1:ℝ) ≤ y^80 := one_le_pow₀ hy
    have h5 : (q:ℝ) ≤ T := by rw [hT]; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    have h6 : 1 * T ≤ y^80*β*T := by
      refine mul_le_mul_of_nonneg_right ?_ hT0.le
      nlinarith
    calc 2*k*β + T ≤ 2*(2*y^80*q)*β + T := by gcongr
      _ ≤ 2*(2*y^80*T)*β + T := by gcongr
      _ ≤ _ := by linarith
  have h7 : Real.log ((2*k*β + T)/T) ≤ 129*10^6*y^2 - 1 := by
    refine (Real.log_le_log (by positivity) h2).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hβ, ← pow_mul, Real.log_pow]
    have e1 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)]
    have e2 : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
    have e3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
    have e4 : (((r+1)*(r+1) : ℕ):ℝ) ≤ (8001*y)*(8001*y) := by
      push_cast; have := H.hry; gcongr
    have e5 : (((r+1)*(r+1) : ℕ):ℝ) * Real.log 3 ≤ (8001*y)*(8001*y)*2 := by gcongr
    push_cast at e5 ⊢
    have := H.hy
    nlinarith
  have h8 := H.q_le
  calc T * (1 + Real.log ((2*k*β + T)/T)) ≤ T * (129*10^6*y^2) := by gcongr; linarith
    _ ≤ (8001*y*q) * (129*10^6*y^2) := by
        have := H.hry
        rw [hT]; gcongr
    _ = 1032129*10^6 * (q*y^3) := by ring
    _ ≤ _ := by
        have h9 : (10:ℝ)^30 ≤ y^5 := by
          calc (10:ℝ)^30 = (10^6)^5 := by norm_num
            _ ≤ y^5 := pow_le_pow_left₀ (by norm_num) H.hy 5
        have h10 : (q*y^3) * 10^30 ≤ 2*Q := by
          refine le_trans (mul_le_mul_of_nonneg_left h9 (by positivity)) (le_trans (le_of_eq ?_) h8)
          ring
        have h11 : 0 ≤ (q:ℝ)*y^3 := by positivity
        linarith

/-- The coordinates of the weights. -/
lemma cost_weights (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) :
    (((E:ℝ)+1)^R)^t * Real.exp (12*(p*√d)) ≤ Real.exp (Q/20) := by
  have hx := H.x1
  have hy := H.y1
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hp := H.hp
  have hE : (0:ℝ) < E + 1 := by positivity
  have h1 : (((E:ℝ)+1)^R)^t = Real.exp ((R*t:ℝ) * Real.log (E+1)) := by
    rw [← pow_mul, ← Real.exp_log (show (0:ℝ) < ((E:ℝ)+1)^(R*t) by positivity), Real.log_pow]
    push_cast; rfl
  rw [h1, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog0 : 0 ≤ Real.log ((E:ℝ)+1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg E : (0:ℝ) ≤ E)])
  have h2 : (R*t:ℝ) * Real.log (E+1) ≤ x^3 := by
    calc _ ≤ (x*x)*x := by
          have := H.hR; have := H.ht; have := H.hl2; gcongr
      _ = _ := by ring
  have hpx : p ≤ x^50 := by
    have h3 : p^2 ≤ (x^50)^2 := by
      have := H.hpy
      calc p^2 ≤ p^2*y^2000 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy)
        _ ≤ k := this
        _ = _ := by rw [H.hk]; ring
    exact le_of_sq_le_sq h3 (by positivity)
  have h4 : √(d:ℝ) ≤ x^13 + 2*p := by
    rw [Real.sqrt_le_left (by positivity)]
    have h5 := H.hd
    have h6 := H.hG
    have h7 : 2*x^25 ≤ x^26 := by
      calc 2*x^25 ≤ x*x^25 := by gcongr; exact le_trans (by norm_num) H.hx
        _ = _ := by ring
    calc (d:ℝ) ≤ x^26 + 2*p^2 := by linarith
      _ ≤ x^26 + 4*x^13*p + 4*p^2 := by nlinarith [show 0 ≤ x^13*p by positivity]
      _ = _ := by ring
  have h8 : 12*(p*√d) ≤ 12*x^63 + 24*p^2 := by
    calc 12*(p*√d) ≤ 12*(p*(x^13+2*p)) := by gcongr
      _ = 12*(p*x^13) + 24*p^2 := by ring
      _ ≤ 12*(x^50*x^13) + 24*p^2 := by gcongr
      _ = _ := by ring
  have h9 : p^2 * 10^6 ≤ 2*Q := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) H.p2_le
    exact H.hy.trans (le_self_pow₀ hy (by norm_num))
  have a1 := H.small (j := 63) (by norm_num)
  have a2 := H.small (j := 3) (by norm_num)
  have a3 : 0 ≤ x^63 := by positivity
  have a4 : 0 ≤ x^3 := by positivity
  linarith [sq_nonneg p]

/-- The remaining parts. -/
lemma cost_rest (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) :
    (((2^h)^((h+1)^3) * ((3^(h+1))^r * ((3^(r+1))^(r+1) * ((3^(r+1))^Δ *
      ((2*(n*E)+1)^(g+(h+1)))^(g+(h+1))))) : ℕ) : ℝ) ≤ Real.exp (Q/20) := by
  have hx := H.x1
  have hx0 : 0 < x := by linarith
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have l3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  have key : ∀ (c : ℝ) (m : ℕ), 0 < c → c^m = Real.exp (m * Real.log c) := by
    intro c m hc
    rw [Real.exp_nat_mul, Real.exp_log hc]
  push_cast
  simp only [← pow_mul]
  rw [key 2 _ (by norm_num), key 3 ((h+1)*r) (by norm_num), key 3 ((r+1)*(r+1)) (by norm_num),
    key 3 ((r+1)*Δ) (by norm_num), key (2*(n*E)+1) _ (by positivity)]
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hh := H.hh
  have hr := H.hr
  have hg := H.hg
  have hΔ : (Δ:ℝ) ≤ x := le_trans (by exact_mod_cast H.hΔ) hr
  have hr' : (r:ℝ) ≤ x := by linarith
  have hh' : (h:ℝ) ≤ x^11 := by linarith
  have hB : 0 ≤ Real.log (2*((n:ℝ)*E)+1) := Real.log_nonneg (by
    have : (0:ℝ) ≤ (n:ℝ)*E := by positivity
    linarith)
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have e1 : (h:ℝ)*((h:ℝ)+1)^3 * Real.log 2 ≤ x^44 := by
    calc _ ≤ x^11*(x^11)^3*1 := by gcongr
      _ = _ := by ring
  have e2 : ((h:ℝ)+1)*r * Real.log 3 ≤ 2*x^44 := by
    calc _ ≤ x^11*x*2 := by gcongr
      _ = 2*x^12 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have e3 : ((r:ℝ)+1)*(r+1) * Real.log 3 ≤ 2*x^44 := by
    calc _ ≤ x*x*2 := by gcongr
      _ = 2*x^2 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have e4 : ((r:ℝ)+1)*Δ * Real.log 3 ≤ 2*x^44 := by
    calc _ ≤ x*x*2 := by gcongr
      _ = 2*x^2 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have e5 : ((g:ℝ)+(h+1))*(g+(h+1)) * Real.log (2*(n*E)+1) ≤ x^53 := by
    calc _ ≤ x^26*x^26*x := by have := H.hl1; gcongr
      _ = _ := by ring
  have a1 := H.small (j := 44) (by norm_num)
  have a2 := H.small (j := 53) (by norm_num)
  have a3 : 0 ≤ x^44 := by positivity
  have a4 : 0 ≤ x^53 := by positivity
  linarith

lemma prod_four {A B C D : ℕ} {e : ℝ} (hA : (A:ℝ) ≤ Real.exp (e/20)) (hB : (B:ℝ) ≤ Real.exp (e/20))
    (hC : (C:ℝ) ≤ Real.exp (e/20)) (hD : (D:ℝ) ≤ Real.exp (e/20)) :
    ((A * (B * (C * D)) : ℕ) : ℝ) ≤ Real.exp (e/5) := by
  push_cast
  have h2 : Real.exp (e/5) = Real.exp (e/20) * (Real.exp (e/20) * (Real.exp (e/20) * Real.exp (e/20))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h2]
  gcongr

/-- The number of descriptions. -/
theorem budget (H : Par x y p k h r n d g G₀ t R E b i Q q Δ μ) {a : ℕ}
    (ha : (a:ℝ) ≤ (((E:ℝ)+1)^R)^t * Real.exp (12*(p*√d))) :
    ((keyBound h r Δ d g (n*E) a ((r+1)*q) n : ℕ) : ℝ) ≤ Real.exp (Q/5) := by
  have h1 : keyBound h r Δ d g (n*E) a ((r+1)*q) n =
      ((2^h)^((h+1)^3) * ((3^(h+1))^r * ((3^(r+1))^(r+1) * ((3^(r+1))^Δ *
      ((2*(n*E)+1)^(g+(h+1)))^(g+(h+1)))))) * (a * ((d * (3^(r+1))^(r+1) + (r+1)*q).choose ((r+1)*q) *
      ((d*3 + n).choose n)^(3^Δ))) := by
    unfold keyBound; ring
  rw [h1]
  exact prod_four H.cost_rest (ha.trans H.cost_weights) H.cost_marked H.cost_free

end Par
end CubeRate
