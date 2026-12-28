module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Review.ProductCompleteProof.Lattice

@[expose] public section

/-! # Sizes of the bound, and classes of tables -/

noncomputable section
namespace SignProjection.Complete

open Set

/-- The number of codes. -/
def bound (d : ℕ) : ℕ := 2^(d * (d + extra d)) * ((d+1).choose 2 + 1)^((d+1).choose 2)

theorem bound_pos (d : ℕ) : 0 < bound d := by unfold bound; positivity

/-- Classes with codes. -/
theorem classes_le {T C : Type} [Fintype C] {R : T → T → Prop} (hR : Equivalence R) (S : Set T)
    (coded : T → C → Prop) (ex : ∀ t ∈ S, ∃ c, coded t c)
    (same : ∀ t ∈ S, ∀ t' ∈ S, ∀ c, coded t c → coded t' c → R t t') :
    ((fun t => {t' ∈ S | R t t'}) '' S).Finite ∧
      ((fun t => {t' ∈ S | R t t'}) '' S).ncard ≤ Fintype.card C := by
  let h : C → Set T := fun c => {t' ∈ S | ∃ t ∈ S, coded t c ∧ R t t'}
  have sub : (fun t => {t' ∈ S | R t t'}) '' S ⊆ range h := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hc⟩ := ex t ht
    refine ⟨c, ?_⟩
    ext t'
    constructor
    · rintro ⟨ht', u, hu, cu, r⟩
      exact ⟨ht', hR.trans (same t ht u hu c hc cu) r⟩
    · rintro ⟨ht', r⟩
      exact ⟨ht', t, ht, hc, r⟩
  refine ⟨(finite_range h).subset sub, (ncard_le_ncard sub (finite_range h)).trans ?_⟩
  rw [← image_univ]
  refine (ncard_image_le finite_univ).trans ?_
  rw [ncard_univ, Nat.card_eq_fintype_card]

theorem extra_le {d k : ℕ} (h : d ≤ 2^k) : 2 * extra d ≤ d * k := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · simp [extra]
  have hd : (0 : ℝ) < d := by exact_mod_cast pos
  have log : Real.logb 2 d ≤ k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hd, Real.rpow_natCast]
    exact_mod_cast h
  have nn : 0 ≤ Real.logb 2 d := Real.logb_nonneg (by norm_num) (by exact_mod_cast pos)
  have le := Nat.floor_le (show 0 ≤ (d/2 : ℝ) * Real.logb 2 d by positivity)
  have : (2 : ℝ) * extra d ≤ d * k := by
    unfold extra
    nlinarith
  exact_mod_cast this

theorem choose_two (d : ℕ) : 2 * (d+1).choose 2 = d * (d+1) := by
  have h := Nat.triangle_succ d
  have h' := Nat.choose_two_right (d+1)
  have e : 2 ∣ d * (d+1) := (Nat.even_mul_succ_self d).two_dvd
  rw [h', Nat.add_sub_cancel, mul_comm (d+1) d]
  exact Nat.mul_div_cancel' e

theorem bound_le {d k : ℕ} (h : d + 1 ≤ 2^k) :
    ∃ e, bound d ≤ 2^e ∧ 2 * e ≤ 2 * d^2 + d^2 * k + 2 * (d * (d+1)) * k := by
  have hp := choose_two d
  set p := (d+1).choose 2
  refine ⟨d * (d + extra d) + (2*k) * p, ?_, ?_⟩
  · rw [bound, pow_add, pow_mul 2 (2*k)]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    calc p + 1 ≤ (d+1)^2 := by nlinarith
      _ ≤ (2^k)^2 := Nat.pow_le_pow_left h 2
      _ = 2^(2*k) := by rw [← pow_mul, mul_comm]
  · have := extra_le (d := d) (k := k) (by omega)
    nlinarith [Nat.mul_le_mul_left d this]

/-- The form in which the bound is used for corank: all ranks from one to `r`, twice. The rank
is `j = d + 1`. -/
theorem sum_bound {r : ℕ} (pos : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 r, 2 * bound (j - 1) ≤ 2^(4 * r^2 * Nat.clog 2 (2*r)) := by
  have hL := Nat.le_pow_clog (b := 2) (by norm_num) (2*r)
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (2*r) = k + 1 :=
    ⟨Nat.clog 2 (2*r) - 1, by
      have := Nat.clog_pos (b := 2) (n := 2*r) (by norm_num) (by omega); omega⟩
  rw [hk] at hL ⊢
  have hr : r ≤ 2^k := by rw [pow_succ] at hL; omega
  have each : ∀ j ∈ Finset.Icc 1 r, 2 * bound (j - 1) ≤ 2^(4 * r^2 * (k+1) - k) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨e, he, le⟩ := bound_le (h2.trans hr)
    calc 2 * bound d ≤ 2 * 2^e := Nat.mul_le_mul_left _ he
      _ = 2^(e+1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have a : d^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) 2
        have b : d * (d+1) ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) h2
        have c : 1 ≤ r^2 := Nat.one_le_pow _ _ pos
        have a' := Nat.mul_le_mul_right k a
        have b' := Nat.mul_le_mul_right k b
        have c' := Nat.mul_le_mul_right k c
        have : e + 1 + k ≤ 4 * r^2 * (k+1) := by nlinarith
        omega
  have kle : k ≤ 4 * r^2 * (k+1) := by
    have c : 1 ≤ r^2 := Nat.one_le_pow _ _ pos
    nlinarith [Nat.mul_le_mul_right k c]
  calc ∑ j ∈ Finset.Icc 1 r, 2 * bound (j - 1)
      ≤ ∑ _j ∈ Finset.Icc 1 r, 2^(4 * r^2 * (k+1) - k) := Finset.sum_le_sum each
    _ = r * 2^(4 * r^2 * (k+1) - k) := by simp
    _ ≤ 2^k * 2^(4 * r^2 * (k+1) - k) := Nat.mul_le_mul_right _ hr
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem log_bound {d : ℕ} (pos : 1 ≤ d) :
    Real.log (bound d) ≤ 7/2 * (d^2 * Real.log (2*d)) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast pos
  have hp := choose_two d
  set p := (d+1).choose 2 with hpd
  have hp' : (2 : ℝ) * p = d * (d+1) := by exact_mod_cast hp
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ld : 0 ≤ Real.log d := Real.log_nonneg hd
  have split : Real.log (2*d) = Real.log 2 + Real.log d :=
    Real.log_mul (by norm_num) (by positivity)
  have ex : (extra d : ℝ) * Real.log 2 ≤ d/2 * Real.log d := by
    have le := Nat.floor_le (show 0 ≤ (d/2 : ℝ) * Real.logb 2 d by
      have := Real.logb_nonneg (b := 2) (by norm_num) hd
      positivity)
    calc (extra d : ℝ) * Real.log 2 ≤ (d/2 * Real.logb 2 d) * Real.log 2 := by
          exact mul_le_mul_of_nonneg_right le l2.le
      _ = d/2 * Real.log d := by
          rw [mul_assoc, Real.logb, div_mul_cancel₀ _ l2.ne']
  have lp : Real.log (p + 1) ≤ 2 * Real.log (2*d) := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [Real.rpow_ofNat]
    nlinarith
  have e : Real.log (bound d) = d * (d + extra d) * Real.log 2 + p * Real.log (p+1) := by
    rw [bound, ← hpd]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have pl : (p : ℝ) ≤ d^2 := by nlinarith
  have nn : 0 ≤ Real.log (2*d) := by rw [split]; positivity
  have a1 : (p : ℝ) * Real.log (p+1) ≤ d^2 * (2 * Real.log (2*d)) :=
    mul_le_mul pl lp (Real.log_nonneg (by linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)])) (by positivity)
  have a2 : (d : ℝ) * (extra d * Real.log 2) ≤ d * (d/2 * Real.log d) :=
    mul_le_mul_of_nonneg_left ex (by positivity)
  have a3 : (d:ℝ)^2 * Real.log 2 ≤ d^2 * Real.log (2*d) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a4 : (d:ℝ)^2 * Real.log d ≤ d^2 * Real.log (2*d) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [e]
  nlinarith

end SignProjection.Complete
