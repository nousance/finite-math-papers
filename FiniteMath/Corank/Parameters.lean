module

public import FiniteMath.Corank.Regime
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform parameters for small corank

First bound the counting factors by (16 n³)^k and the concentration
factor by 2^(δ n).  For the finite constraints we choose q, d, L, T
before n and k.  A single small upper bound on k/n then pays for every
linear term in k, including the terms involving the grid moment T.
-/

noncomputable section
namespace Regime
open Filter

variable {n k : ℕ} {δ τ : ℝ}

private lemma eventually_polynomial (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 16 * (n:ℝ)^3 ≤ ((2:ℝ)^δ)^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (Real.one_lt_rpow
    (by norm_num : (1:ℝ) < 2) hd)
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1/16)] with n hn
  have ht := (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^δ)^n)).mp hn
  linarith only [ht]

private lemma threshold_le (hd : 0 < δ) : 1 + δ/2 ≤ (2:ℝ)^δ := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hl hd.le])
    (Real.add_one_le_exp _)

private lemma counting_le (p : Regime n k δ τ) :
    2 * (n:ℝ)^k * (2 * (k+1:ℝ) * (p.J+1:ℝ)^k) ≤ (16 * (n:ℝ)^3)^k := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast p.hn
  have hk : (k:ℝ) ≤ n := by exact_mod_cast p.hkn
  have hJ : (p.J:ℝ) ≤ n := by
    exact_mod_cast (Nat.le_mul_of_pos_right p.J p.hk).trans
      ((Nat.le_add_left _ _).trans p.hcut)
  have hh : 4 * (k+1:ℝ) ≤ (8 * (n:ℝ))^k := by
    refine (by linarith : 4 * (k+1:ℝ) ≤ 8 * (n:ℝ)).trans ?_
    exact le_self_pow₀ (by linarith) (Nat.ne_of_gt p.hk)
  calc
    _ = 4 * (k+1:ℝ) * (n:ℝ)^k * (p.J+1:ℝ)^k := by ring
    _ ≤ (8 * (n:ℝ))^k * (n:ℝ)^k * (2 * (n:ℝ))^k := by
      have h : (p.J+1:ℝ) ≤ 2 * (n:ℝ) := by linarith
      gcongr
    _ = _ := by rw [← mul_pow, ← mul_pow]; ring_nf

/-- The two rounding and counting estimates needed to absorb all overhead. -/
theorem bound_le (p : Regime n k δ τ)
    (hpoly : 16 * (n:ℝ)^3 ≤ ((2:ℝ)^δ)^n)
    (hJ : (1-2*δ)*n ≤ (p.J:ℝ)*k) :
    p.bound ≤ (2:ℝ)^(-(1 - 4*δ)*n*k) := by
  have hd := p.hδ
  have hk : (1:ℝ) ≤ k := by exact_mod_cast p.hk
  unfold bound fixed
  rw [← mul_div_assoc, ← mul_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (((2:ℝ)^δ)^n)^k * ((2:ℝ)^δ)^n := by
      refine mul_le_mul ((counting_le p).trans (pow_le_pow_left₀ (by positivity) hpoly k))
        (pow_le_pow_left₀ (by positivity) (threshold_le hd) n) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_natCast (2:ℝ) (p.J*k*k),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg k : (0:ℝ) ≤ k),
        mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ δ*n)]

/-- All costs that must fit inside the middle block are linear in k. -/
private def cost (q d L T : ℕ) : ℕ := 4 * (2 * (66*q + 1 + d)) * T + L + 2

private lemma cost_bounds {q d L T : ℕ} (hk : 1 ≤ k) (hT : 0 < T) :
    k ≤ cost q d L T * k ∧
    L*k + 1 ≤ cost q d L T * k ∧
    2 * ((66*q+1)*k+d+1) ≤ cost q d L T * k ∧
    4 * (2 * (66*q+1+d) * k) * T ≤ cost q d L T * k := by
  have h : cost q d L T * k = 4 * (2 * (66*q+1+d) * k) * T + L*k + 2*k := by
    unfold cost
    ring
  have h1 : 2 * ((66*q+1)*k+d+1) ≤ 2 * (66*q+1+d) * k + 2*k := by
    nlinarith only [Nat.le_mul_of_pos_right d hk, hk]
  have h2 := Nat.le_mul_of_pos_right (2 * (66*q+1+d) * k) hT
  have h3 : 4 * (2 * (66*q+1+d) * k) * T = 4 * (2 * (66*q+1+d) * k * T) := by ring
  omega

private lemma realize {q d L T m : ℕ} (hd : 0 < δ) (hd' : δ < 1/8)
    (ht : 0 < τ) (ht' : τ < 1/2) (hk : 1 ≤ k)
    (hL : L = 12*q + 1) (hT : 0 < T)
    (hpow : (2:ℝ)^L * Grid.q L ^ T ≤ 1) (hpow' : Grid.q L ^ T ≤ 1/2)
    (hε : 1 / (2:ℝ)^d ≤ δ/4) (hq : n ≤ q * m)
    (hm : (m:ℝ) ≤ δ*n/8)
    (hcost : ((cost q d L T * k : ℕ):ℝ) ≤ τ/8*m) :
    ∃ p : Regime n k δ τ, (1-2*δ)*n ≤ (p.J:ℝ)*k := by
  obtain ⟨hc1,hc2,hc3,hc4⟩ := cost_bounds (q:=q) (d:=d) (L:=L) hk hT
  have hcm : cost q d L T * k ≤ m := by
    have ht0 := mul_le_mul_of_nonneg_right ht'.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    exact_mod_cast (by linarith only [ht0, hcost, (Nat.cast_nonneg m : (0:ℝ) ≤ m)] :
      ((cost q d L T * k : ℕ):ℝ) ≤ m)
  have hkm := hc1.trans hcm
  have hδn := mul_le_mul_of_nonneg_right hd'.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h3m : 3*m ≤ n := by
    exact_mod_cast (by linarith only [hδn, hm, (Nat.cast_nonneg n : (0:ℝ) ≤ n)] : 3*(m:ℝ) ≤ n)
  have hmn : m ≤ n := by omega
  have hkn := hkm.trans hmn
  have hkr : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  let J := ⌊(1-δ)*n/k⌋₊
  have hJ : L ≤ J := by
    apply Nat.le_floor
    rw [le_div_iff₀ hkr]
    have h : (L:ℝ)*k ≤ m := by exact_mod_cast (Nat.le_succ _).trans (hc2.trans hcm)
    linarith only [h, hδn, hm, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hcut : 4*m + J*k ≤ n := by
    have h : (J:ℝ) ≤ (1-δ)*n/k := Nat.floor_le (by
      have h : 0 ≤ 1-δ := by linarith
      positivity)
    have h' := (le_div_iff₀ hkr).mp h
    exact_mod_cast (by linarith only [hm, h', mul_nonneg hd.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)] :
      4*(m:ℝ) + (J:ℝ)*k ≤ n)
  have hsmall : (66*q+1)*k+d+1 ≤ m/2 := by omega
  have hpivot : (k:ℝ) ≤ τ/2*n := by
    refine le_trans (le_trans (by exact_mod_cast hc1) hcost) ?_
    have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
    norm_num
  have hmany : ((L*k:ℕ):ℝ) + 1 ≤ τ/8*m :=
    le_trans (by exact_mod_cast hc2) hcost
  have hlow : ((2*(66*q+1+d)*k*T:ℕ):ℝ) ≤ τ/8*m := by
    have h : 2*(66*q+1+d)*k*T ≤ cost q d L T*k := by
      refine le_trans ?_ hc4
      rw [mul_assoc 4]
      omega
    exact le_trans (by exact_mod_cast h) hcost
  have hgrid : 10*n + 4*(2*(66*q+1+d)*k)*T ≤ (L-1)*m := by
    rw [hL, Nat.add_sub_cancel]
    linarith only [hc4.trans hcm, hmn, hq, Nat.zero_le n]
  let p : Regime n k δ τ := {
    q := q, d := d, m := m, J := J, L := L, T := T,
    hn := hk.trans hkn, hk := hk, hkn := hkn,
    hδ := hd, hδ' := hd', hτ := ht, hτ' := ht',
    hL := by omega, hJ := hJ, hT := hT,
    hpow := hpow, hpow' := hpow', hε := hε,
    hq := hq, hcut := hcut, hsmall := hsmall, hsize := by omega,
    hpivot := hpivot, hmany := hmany, hlow := hlow, hgrid := hgrid }
  refine ⟨p, ?_⟩
  change (1-2*δ)*n ≤ (J:ℝ)*k
  have h : (1-δ)*n/k < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have h' := (div_lt_iff₀ hkr).mp h
  have hkm' : (k:ℝ) ≤ m := by exact_mod_cast hkm
  linarith only [h', hm, hkm', (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- A uniform interval of coranks, including every fixed positive corank.
All constants are chosen before n and k. -/
theorem eventually_exists {δ τ : ℝ} (hd : 0 < δ) (hd' : δ < 1/8)
    (ht : 0 < τ) (ht' : τ < 1/2) :
    ∃ N : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ n k : ℕ, N ≤ n → 1 ≤ k → (k:ℝ) ≤ α*n →
      ∃ p : Regime n k δ τ, p.bound ≤ (2:ℝ)^(-(1 - 4*δ)*n*k) := by
  obtain ⟨q, hq⟩ := exists_nat_ge (16/δ)
  have hq' := (div_le_iff₀ hd).mp hq
  obtain ⟨d, hdε⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually_le_const (by positivity : 0 < δ/4)).exists
  have hε : 1 / (2:ℝ)^d ≤ δ/4 := by simpa [div_pow] using hdε
  let L := 12*q + 1
  obtain ⟨T, hT, hpow, hpow'⟩ :=
    ((eventually_gt_atTop 0).and (Grid.eventually_q_pow L)).exists
  let C := cost q d L T
  have hC : 0 < (C:ℝ) := by unfold C cost; positivity
  let α := (τ/8)*(δ/16)/(C:ℝ)
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_polynomial hd).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (16/δ)))
  refine ⟨N, α, hα, ?_⟩
  intro n k hn hk hkn
  obtain ⟨hpoly,hn'⟩ := hN n hn
  let m := ⌊δ*n/8⌋₊
  have hm : (m:ℝ) ≤ δ*n/8 := Nat.floor_le (by positivity)
  have hm' : δ/16*n ≤ (m:ℝ) := by
    have h : δ*n/8 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h, (div_le_iff₀ hd).mp hn']
  have hqm : n ≤ q*m := by
    have h : (n:ℝ) ≤ (q:ℝ)*m := by
      linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg q : (0:ℝ) ≤ q),
        mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact_mod_cast h
  have hcost : ((C*k:ℕ):ℝ) ≤ τ/8*m := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (C:ℝ)*(α*n) := mul_le_mul_of_nonneg_left hkn hC.le
      _ = (τ/8)*(δ/16*n) := by unfold α; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
  obtain ⟨p, hJ⟩ := realize hd hd' ht ht' hk (show L = 12*q + 1 from rfl)
    hT (hpow.trans (by norm_num)) hpow' hε hqm hm hcost
  exact ⟨p, p.bound_le hpoly hJ⟩

end Regime
