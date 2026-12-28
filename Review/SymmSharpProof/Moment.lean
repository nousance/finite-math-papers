module

public import Review.SymmNameCoreProof.Atom
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-! # A small even moment for the biased character factor

The exact unweighted moment is `SymmName.one_dim`. A pointwise
comparison with a lower even moment gives the biased version uniformly
over all sufficiently large primes.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset FiniteMath.SymmName
open scoped Classical

theorem central_upper (k : ℕ) :
    ((k:ℝ)+1)*(k.centralBinom:ℝ)^2 ≤ ((4:ℝ)^k)^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : ((k:ℝ)+1)*((k+1).centralBinom:ℝ) =
        2*(2*k+1)*(k.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast
    rw [pow_succ (4:ℝ) k]
    apply le_of_mul_le_mul_left _ (show 0 < ((k:ℝ)+1)^2 by positivity)
    have a : ((k:ℝ)+2)*(2*(2*k+1))^2 ≤ 16*((k:ℝ)+1)^3 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have b := mul_le_mul_of_nonneg_right a (show 0 ≤ (k.centralBinom:ℝ)^2 by positivity)
    have c := mul_le_mul_of_nonneg_left ih (show 0 ≤ 16*((k:ℝ)+1)^2 by positivity)
    have e := congrArg (fun x : ℝ => ((k:ℝ)+2)*x^2) h
    linarith only [b,c,e]

theorem small_central {ε : ℝ} (ε0 : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ((2*k).choose k : ℝ) ≤ ε * 4^k := by
  obtain ⟨k,hk⟩ := exists_nat_ge (1/ε^2)
  have pos : 0 < k := by exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < 1/ε^2) hk
  refine ⟨k,pos,?_⟩
  rw [div_le_iff₀ (by positivity)] at hk
  rw [← Nat.centralBinom_eq_two_mul_choose]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  refine (central_upper k).trans ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by nlinarith)

def factor (p : ℝ) (z : ℂ) : ℂ := (1-p) + p*z

theorem factor_sq (p : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖factor p z‖^2 = 1 - 4*p*(1-p)*(1 - ‖1+z‖^2/4) := by
  have h : ‖z‖^2 = 1 := by rw [hz, one_pow]
  simp only [factor,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im] at h ⊢
  linear_combination (2*p^2-p)*h

theorem tiny_power {p ε : ℝ} (p0 : 0 < p) (p1 : p < 1) (ε0 : 0 < ε) (k : ℕ) :
    ∃ h : ℕ, 0 < h ∧ k ≤ h ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖factor p z‖^(2*h) ≤ ‖1+z‖^(2*k) / 4^k + ε := by
  let a := 4*p*(1-p)
  have a0 : 0 < a := by unfold a; have := sub_pos.2 p1; positivity
  have a1 : a ≤ 1 := by unfold a; nlinarith [sq_nonneg (2*p-1)]
  let δ := min 1 (ε/(k+1))
  have d0 : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have base0 : 0 ≤ 1-a*δ := by nlinarith
  have base1 : 1-a*δ < 1 := by nlinarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ε0 base1
  refine ⟨n+k+1, by omega, by omega, fun z hz => ?_⟩
  let y := ‖1+z‖^2/4
  have y0 : 0 ≤ y := by unfold y; positivity
  have y1 : y ≤ 1 := by
    have h : ‖1+z‖ ≤ 2 := by simpa [hz,one_add_one_eq_two] using norm_add_le (1:ℂ) z
    unfold y
    nlinarith [norm_nonneg (1+z)]
  rw [pow_mul, pow_mul, ← div_pow]
  have eq : ‖factor p z‖^2 = 1-a*(1-y) := factor_sq p hz
  by_cases cut : y ≤ 1-δ
  · have h : ‖factor p z‖^2 ≤ 1-a*δ := by nlinarith
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans ((pow_le_pow_of_le_one base0 base1.le
      (by omega : n ≤ n+k+1)).trans (hn.le.trans (le_add_of_nonneg_left (pow_nonneg y0 _))))
  · have h : ‖factor p z‖^2 ≤ 1 := by nlinarith
    refine (pow_le_one₀ (sq_nonneg _) h).trans ?_
    have kd := (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).1 (min_le_right 1 (ε/(k+1)))
    have lhs : 1+(k:ℝ)*(-δ) ≤ (1+(-δ))^k := one_add_mul_le_pow (by linarith) k
    have ky := pow_le_pow_left₀ (by linarith : 0 ≤ 1+(-δ)) (by linarith : 1+(-δ) ≤ y) k
    change 1 ≤ y^k + ε
    unfold δ at *; linarith

def SmallMoment (p μ : ℝ) (h : ℕ) : Prop :=
  ∀ (P : ℕ) [Fact P.Prime], 2*h < P →
    ∑ z : ZMod P, ‖factor p (ZMod.stdAddChar z)‖^(2*h) ≤ P*μ

theorem small_moment {p μ : ℝ} (p0 : 0 < p) (p1 : p < 1) (μ0 : 0 < μ) :
    ∃ h : ℕ, 0 < h ∧ SmallMoment p μ h := by
  obtain ⟨k,-,cb⟩ := small_central (half_pos μ0)
  obtain ⟨h,h0,kh,point⟩ := tiny_power p0 p1 (half_pos μ0) k
  refine ⟨h,h0,fun P _ hP => ?_⟩
  refine (sum_le_sum (s := univ) (fun z _ => point (ZMod.stdAddChar z) (AddChar.norm_apply _ _))).trans ?_
  rw [sum_add_distrib, ← sum_div, one_dim k (by omega : 2*k < P), sum_const, card_univ, ZMod.card,
    nsmul_eq_mul]
  have bound := (div_le_iff₀ (by positivity : 0 < (4:ℝ)^k)).2 cb
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) P)]

end FiniteMath.SymmWeight.Sharp
