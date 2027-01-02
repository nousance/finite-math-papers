module

public import Review.SymmLawsLossProof.Estimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The loss in the lower construction -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

theorem lam_ge {η : ℝ} (η0 : 0 < η) (η1 : η < 1/2) : 2 ≤ lg (2/η) := by
  have h : (2:ℝ)^(2:ℕ) ≤ 2/η := by rw [le_div_iff₀ η0]; linarith
  refine le_trans (le_of_eq ?_) (lg_mono (by norm_num) h)
  unfold lg; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num

/-- Linear loss when the background stays away from its full size, or is empty. -/
theorem linear {η σ : ℝ} (η0 : 0 < η) (η1 : η < 1/2) (σ0 : 0 < σ) :
    ∃ (t₀ : ℕ) (C : ℝ), 0 ≤ C ∧ 8 ≤ t₀ ∧ ∀ (n m t : ℕ) (x : ℝ), t₀ ≤ t → t ≤ n → x ≤ m → η * free n t ≤ x →
      x ≤ (1-η) * free n t → ((m:ℝ) = x ∨ σ * (n.choose 2 : ℕ) ≤ ((n.choose 2 : ℕ) - free n t) - ((m:ℝ)-x)) →
      0 < count n m t true ∧ gain x (free n t - x) ≤ lg (count n m t true) + C*n := by
  set h : ℕ := ⌈200/σ⌉₊ + 2 with hh
  have hσ : 200/σ ≤ h := by rw [hh]; push_cast; linarith [Nat.le_ceil (200/σ)]
  have h0 : (0:ℝ) < h := by rw [hh]; positivity
  have Λ := lam_ge η0 η1
  refine ⟨max (2*h+8) (max ⌈8/σ⌉₊ ⌈22*((h:ℝ)+6)/η⌉₊), (3*((h:ℝ)+5) + 4)*lg (2/η) + 2, by positivity,
    le_trans (by omega) (le_max_left _ _), ?_⟩
  intro n m t x ht htn hxm hx1 hx2 hc
  have t1 : 2*h+8 ≤ t := (le_max_left _ _).trans ht
  have t2 : 8/σ ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans ht)
  have t3 : 22*((h:ℝ)+6)/η ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t8 : (8:ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
  have hn : 2*(h:ℝ)+8 ≤ n := le_trans (by exact_mod_cast t1) nt
  have n0 : (0:ℝ) < n := by linarith
  have fg := free_ge (n := n) (by omega) htn
  have f0 : 0 < free n t := lt_of_lt_of_le (by positivity) fg
  have hΔ : (m:ℝ) = x ∨ ((m:ℝ)-x) - (((n.choose 2 : ℕ):ℝ) - free n t) + 2*n + (25*((n:ℝ)-t)^2/h + h) ≤ 2*n := by
    rcases hc with hc | hc
    · exact Or.inl hc
    right
    have M1 := choose_ge (n := n) (by omega)
    have M2 : σ*((n:ℝ)^2/4) ≤ σ * (n.choose 2 : ℕ) := by gcongr
    have d1 : 25*((n:ℝ)-t)^2/h ≤ σ*(n:ℝ)^2/8 := by
      rw [div_le_iff₀ h0]
      rw [div_le_iff₀ σ0] at hσ
      have : ((n:ℝ)-t)^2 ≤ (n:ℝ)^2 := by gcongr; linarith
      nlinarith [sq_nonneg (n:ℝ)]
    have d2 : (h:ℝ) ≤ σ*(n:ℝ)^2/8 := by
      rw [div_le_iff₀ σ0] at t2
      have : 8 ≤ σ*n := by nlinarith
      nlinarith
    linarith
  obtain ⟨N0, B, -⟩ := bound (h := h) (Δ := 2*n) (by omega) t1 htn η0 η1 hxm hx1 hx2 f0 (by positivity) hΔ (by
    rw [div_le_iff₀ η0] at t3
    have : η/4*(3/8*((n:ℝ)*t)) ≤ η/4*free n t := by gcongr
    have : (22*((h:ℝ)+6))*n ≤ t*η*n := by gcongr
    nlinarith)
  refine ⟨N0, B.trans (le_of_eq (by ring))⟩

set_option maxHeartbeats 4000000 in
/-- The two estimates when `t` is linear in `n`. -/
theorem curved {η : ℝ} (η0 : 0 < η) (η1 : η < 1/2) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n m t : ℕ) (x : ℝ), n₀ ≤ n → t ≤ n → η * (n.choose 2 : ℕ) ≤ free n t → x ≤ m →
      η * free n t ≤ x → x ≤ (1-η) * free n t → (m:ℝ) - x ≤ (n.choose 2 : ℕ) - free n t →
      0 < count n m t true ∧
      gain x (free n t - x) ≤ lg (count n m t true) + C*(n + ((n:ℝ)-t) * Real.sqrt n) ∧
      (x = free n t/2 → free n t ≤ lg (count n m t true) + C*(n + ((n:ℝ)-t)^(4/3:ℝ))) := by
  have Λ := lam_ge η0 η1
  set ε := η^2/2000 with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by rw [hε]; nlinarith
  refine ⟨max ⌈(1344/η^2)^2⌉₊ ⌈1/ε^3⌉₊, 76*lg (2/η) + 2 + (10 + 121600/η), by positivity, ?_⟩
  intro n m t x hn htn hM hxm hx1 hx2 hx3
  have n1 : (1344/η^2)^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have n2 : 1/ε^3 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have ηi : 1344 ≤ 1344/η^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have w1 : 1344/η^2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le n1
  set w := Real.sqrt n with hw
  have w0 : 0 < w := by linarith
  have ww : w*w = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have wn : 1344*w ≤ n := by nlinarith
  have nbig : (1344:ℝ) ≤ n := by nlinarith
  have n0 : (0:ℝ) < n := by linarith
  have nN : 2 ≤ n := by exact_mod_cast (by linarith : (2:ℝ) ≤ n)
  have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t00 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have M1 := choose_ge (n := n) nN
  have fη : η*(n:ℝ)^2/4 ≤ free n t := by
    refine le_trans ?_ hM
    have : η*((n:ℝ)^2/4) ≤ η*(n.choose 2 : ℕ) := by gcongr
    linarith
  have f0 : 0 < free n t := lt_of_lt_of_le (by positivity) fη
  have tη : η*n/2 ≤ t := by
    have := fη.trans (free_upper htn)
    have h2 : (n:ℝ)*(η*n/2) ≤ n*t := by nlinarith
    exact le_of_mul_le_mul_left h2 n0
  have ηw : 1344 ≤ η^2*w := by rwa [div_le_iff₀ (by positivity), mul_comm] at w1
  set d := (n:ℝ)-t with hd
  have d0 : 0 ≤ d := by linarith
  have dn : d ≤ n := by linarith
  have fs : η^2*(n:ℝ)^2/16 ≤ η/4*free n t := by
    have : η/4*(η*(n:ℝ)^2/4) ≤ η/4*free n t := by gcongr
    nlinarith
  have hDrop : ∀ (h : ℕ), ((m:ℝ)-x) - (((n.choose 2 : ℕ):ℝ) - free n t) + 2*n + (25*d^2/h + h) ≤ 2*n + (25*d^2/h + h) := by
    intro h; linarith
  -- first choice
  obtain ⟨N0, B1⟩ : 0 < count n m t true ∧ gain x (free n t - x) ≤ lg (count n m t true) + (76*lg (2/η)+2)*(n + d*w) := by
    set h : ℕ := 2 + ⌈d/w⌉₊ with hh
    have h1 : d/w + 2 ≤ h := by rw [hh]; push_cast; linarith [Nat.le_ceil (d/w)]
    have h2 : (h:ℝ) ≤ 3 + d/w := by rw [hh]; push_cast; linarith [Nat.ceil_lt_add_one (div_nonneg d0 w0.le)]
    have dw : 0 ≤ d/w := by positivity
    have h0 : (0:ℝ) < h := by linarith
    have e1 : d/w*n = d*w := by rw [← ww]; field_simp
    have dw0 : 0 ≤ d*w := by positivity
    have hn' : (h:ℝ)*n ≤ 3*n + d*w := by nlinarith
    have e2 : 25*d^2/h ≤ 25*(d*w) := by
      rw [div_le_iff₀ h0]
      have : d ≤ h*w := by rw [← div_le_iff₀ w0]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this d0]
    have hle : (h:ℝ) ≤ h*n := by nlinarith
    have dwn : d*w ≤ n*w := by gcongr
    have nwn : (672:ℝ)*(2*(n*w)) ≤ η^2*(n:ℝ)^2 := by
      have : (n:ℝ)*w*1344 ≤ n*w*(η^2*w) := by gcongr
      calc (672:ℝ)*(2*(n*w)) = n*w*1344 := by ring
        _ ≤ _ := this
        _ = η^2*(n*(w*w)) := by ring
        _ = _ := by rw [ww]; ring
    have Pn : (n:ℝ) + d*w ≤ 2*(n*w) := by nlinarith
    have dwb : d/w ≤ w := by rw [div_le_iff₀ w0, ww]; exact dn
    have ht : 2*h+8 ≤ t := by
      have : (2:ℝ)*h+8 ≤ t := by
        have h3 : 672 * w ≤ η*n/2 := by
          have : 1344 ≤ η*w := by nlinarith
          rw [← ww]; nlinarith
        linarith
      exact_mod_cast this
    obtain ⟨N0, B, -⟩ := bound (h := h) (Δ := 2*n + (25*d^2/h + h)) (by omega) ht htn η0 η1 hxm hx1 hx2 f0
      (by positivity) (Or.inr (hDrop h)) (by linarith)
    refine ⟨N0, B.trans ?_⟩
    have : (3*(((h:ℝ)+5)*n) + 2*(2*n + (25*d^2/h + h))) * lg (2/η) ≤ (76*(n+d*w)) * lg (2/η) := by
      gcongr; linarith
    linarith
  refine ⟨N0, B1.trans ?_, fun hx => ?_⟩
  · have : 0 ≤ (10+121600/η)*((n:ℝ)+d*w) := by positivity
    linarith
  -- second choice
  · set v := d^(2/3:ℝ) with hv
    have v0 : 0 ≤ v := Real.rpow_nonneg d0 _
    have v2 : d^(4/3:ℝ) = v^2 := by rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul d0]; norm_num
    have v3 : v^3 = d^2 := by rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul d0]; norm_num
    rw [v2]
    have vn : v ≤ ε*n := by
      by_contra hc
      push Not at hc
      have h1 : (ε*n)^3 < v^3 := by gcongr
      rw [v3] at h1
      have h2 : d^2 ≤ (n:ℝ)^2 := by gcongr
      rw [div_le_iff₀ (by positivity)] at n2
      have h3 : (n:ℝ)^2 ≤ (ε*n)^3 := by
        calc (n:ℝ)^2 = n^2*1 := by ring
          _ ≤ n^2*(n*ε^3) := by gcongr
          _ = _ := by ring
      linarith
    have un : v^2 ≤ ε^2*(n:ℝ)^2 := by rw [← mul_pow]; gcongr
    have εε : ε^2 ≤ ε := by nlinarith
    have un' : v^2 ≤ ε*(n:ℝ)^2 := un.trans (by gcongr)
    have un2 : v^2 ≤ (n:ℝ)^2 := un'.trans (by nlinarith [sq_nonneg (n:ℝ)])
    set r := v^2/n with hr
    have r0 : 0 ≤ r := by positivity
    have rn : r*n = v^2 := by rw [hr]; field_simp
    have rε : r ≤ ε*n := by rw [hr, div_le_iff₀ n0]; linarith
    set h : ℕ := 2 + ⌈r⌉₊ with hh
    have h1 : r + 2 ≤ h := by rw [hh]; push_cast; linarith [Nat.le_ceil r]
    have h2 : (h:ℝ) ≤ 3 + r := by rw [hh]; push_cast; linarith [Nat.ceil_lt_add_one r0]
    have h0 : (0:ℝ) < h := by linarith
    have hn' : (h:ℝ)*n ≤ 3*n + v^2 := by nlinarith
    have hle : (h:ℝ) ≤ h*n := by nlinarith
    have e2 : 25*d^2/h ≤ 25*(v*n) := by
      rw [div_le_iff₀ h0, ← v3]
      have : r*n ≤ h*n := by gcongr; linarith
      rw [rn] at this
      nlinarith [mul_le_mul_of_nonneg_left this v0]
    have vnn : v*n ≤ ε*(n:ℝ)^2 := by nlinarith
    have εe : ε*(n:ℝ)^2 = η^2*(n:ℝ)^2/2000 := by rw [hε]; ring
    have ηn : (1344:ℝ)*n ≤ η^2*(n:ℝ)^2 := by
      have : 1344 ≤ η^2*n := ηw.trans (by gcongr; linarith)
      nlinarith
    have ht : 2*h+8 ≤ t := by
      have : (2:ℝ)*h+8 ≤ t := by
        have h3 : ε*n ≤ η*n/2000 := by
          rw [hε]
          have : η^2 ≤ η := by nlinarith
          have := mul_le_mul_of_nonneg_right this n0.le
          linarith
        have h4 : 1344 ≤ η*n := by nlinarith
        linarith
      exact_mod_cast this
    obtain ⟨-, -, B⟩ := bound (h := h) (Δ := 2*n + (25*d^2/h + h)) (by omega) ht htn η0 η1 hxm hx1 hx2 f0
      (by positivity) (Or.inr (hDrop h)) (by linarith)
    have B := B hx
    set Q := 3*(((h:ℝ)+5)*n) + 2*(2*n + (25*d^2/h + h)) with hQ
    have Q0 : 0 ≤ Q := by positivity
    have Q1 : Q ≤ n*(34 + 5*r + 50*v) := by
      have : (n:ℝ)*(34 + 5*r + 50*v) = 34*n + 5*v^2 + 50*(v*n) := by rw [← rn]; ring
      rw [this]; linarith
    have r2 : r^2 ≤ v^2 := by
      have : r^2 * (n:ℝ)^2 ≤ v^2*(n:ℝ)^2 := by
        rw [← mul_pow, rn, sq (v^2)]; gcongr
      exact le_of_mul_le_mul_right this (by positivity)
    have Q2 : Q^2 ≤ (n:ℝ)^2*(7600*(1+v^2)) := by
      calc Q^2 ≤ (n*(34 + 5*r + 50*v))^2 := by gcongr
        _ = (n:ℝ)^2*(34 + 5*r + 50*v)^2 := by ring
        _ ≤ (n:ℝ)^2*(7600*(1+v^2)) := by
          gcongr
          nlinarith [sq_nonneg (34-5*r), sq_nonneg (34-50*v), sq_nonneg (5*r-50*v)]
    have Q3 : 4*Q^2/free n t ≤ 121600/η*(n+v^2) := by
      calc 4*Q^2/free n t ≤ 4*((n:ℝ)^2*(7600*(1+v^2)))/(η*(n:ℝ)^2/4) := by gcongr
        _ = 121600/η*(1+v^2) := by field_simp; ring
        _ ≤ _ := by gcongr; linarith
    have : 0 ≤ (76*lg (2/η)+2)*((n:ℝ)+v^2) := by positivity
    have hr' : ((h:ℝ)+5)*n + 2*n ≤ 10*(n+v^2) := by nlinarith [sq_nonneg v]
    linarith

end FiniteMath.SymmLaws
