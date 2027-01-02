module

public import Review.ExpansionSecondProof.Basic
public import Review.ExpansionSecondProof.Ball
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # Letters, their transforms, and tests modulo q -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open ZMod (stdAddChar)
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- Original letters use the values 0, 1, −1 and replacement letters the values 0, 2, −2. -/
def val : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

variable {q : ℕ} [NeZero q] {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Fourier inversion for the event that a residue vanishes. -/
theorem inversion (p : Ω → ℝ) (X : Ω → ZMod q) :
    (q : ℂ) * (mass p (fun y => X y = 0) : ℂ) =
      ∑ h : ZMod q, ∑ y, (p y : ℂ) * stdAddChar (h * X y) := by
  rw [sum_comm]
  have h (y : Ω) : ∑ h : ZMod q, (p y : ℂ) * stdAddChar (h * X y) =
      (q : ℂ) * ((if X y = 0 then p y else 0 : ℝ) : ℂ) := by
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
    split <;> simp [mul_comm]
  simp only [h, ← mul_sum, mass, Complex.ofReal_sum]
  congr 1
  exact sum_congr rfl fun y _ => by congr

/-- The transform of a letter law. -/
def phi (l : Fin 5 → ℝ) (t : ZMod q) : ℂ := ∑ a, (l a : ℂ) * stdAddChar ((val a : ZMod q) * t)

/-- The value modulo q of the test v on a word. -/
def test (v : ι → ZMod q) (y : ι → Fin 5) : ZMod q := ∑ i, v i * (val (y i) : ZMod q)

theorem trans_word (l : ι → Fin 5 → ℝ) (v : ι → ZMod q) (h : ZMod q) :
    ∑ y : ι → Fin 5, (weight l y : ℂ) * stdAddChar (h * test v y) = ∏ i, phi (l i) (h * v i) := by
  unfold phi
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, ← char_sum, weight, Complex.ofReal_prod]
  congr 2
  rw [test, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem word_inversion (l : ι → Fin 5 → ℝ) (v : ι → ZMod q) :
    (q : ℂ) * (mass (weight l) (fun y => test v y = 0) : ℂ) =
      ∑ h : ZMod q, ∏ i, phi (l i) (h * v i) := by
  rw [inversion]
  exact sum_congr rfl fun h _ => trans_word l v h

theorem mass_test_le (l : ι → Fin 5 → ℝ) (v : ι → ZMod q) :
    q * mass (weight l) (fun y => test v y = 0) ≤ ∑ h : ZMod q, ∏ i, ‖phi (l i) (h * v i)‖ := by
  have h := congrArg (fun z : ℂ => ‖z‖) (word_inversion l v)
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
  calc (q : ℝ) * mass (weight l) (fun y => test v y = 0)
      ≤ q * |mass (weight l) (fun y => test v y = 0)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    _ = _ := h
    _ ≤ ∑ h : ZMod q, ‖∏ i, phi (l i) (h * v i)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_prod]

/-- If the transforms are real, inversion is an identity between real numbers. -/
theorem mass_test_eq (l : ι → Fin 5 → ℝ) (v : ι → ZMod q) (f : ι → ZMod q → ℝ)
    (hf : ∀ i t, phi (l i) t = (f i t : ℂ)) :
    q * mass (weight l) (fun y => test v y = 0) = ∑ h : ZMod q, ∏ i, f i (h * v i) := by
  have h := word_inversion l v
  simp only [hf] at h
  exact_mod_cast h

/-- A Gaussian bound on the transform, uniform in the modulus. -/
def Mild (a : ℝ) (l : Fin 5 → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (t : ZMod q), ‖phi l t‖ ≤ Real.exp (-(a * sn (2 * t)))

theorem mass_test_le_ball {a : ℝ} (l : ι → Fin 5 → ℝ) (hl : ∀ i, Mild a (l i))
    (v : ι → ZMod q) :
    q * mass (weight l) (fun y => test v y = 0) ≤
      ∑ h : ZMod q, Real.exp (-(a * ball (fun i => 2 * v i) h)) := by
  refine (mass_test_le l v).trans (sum_le_sum fun h _ => ?_)
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hl i q (h * v i)).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  rw [ball, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm]

omit [DecidableEq ι] in
theorem sum_exp_ball_le {p : ℕ} [Fact p.Prime] {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s)
    (w : ι → ZMod p) (hw : s ≤ (univ.filter fun i => w i ≠ 0).card) :
    ∑ h : ZMod p, Real.exp (-(a * ball w h)) ≤ 1 + 2 * p / Real.sqrt (a * s) := by
  set S := univ.filter fun i => w i ≠ 0
  have hS : 0 < S.card := by omega
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS
  have h₁ (h : ZMod p) : Real.exp (-(a * ball w h)) ≤
      ∑ i ∈ S, (1 / (S.card : ℝ)) * Real.exp (-(a * S.card * sn (h * w i))) := by
    have hb : ∑ i ∈ S, sn (h * w i) ≤ ball w h :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sn_nonneg _
    have hj := convexOn_exp.map_sum_le (t := S) (w := fun _ => 1 / (S.card : ℝ))
      (p := fun i => -(a * S.card * sn (h * w i))) (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    refine le_trans (Real.exp_le_exp.mpr ?_) hj
    have : ∑ i ∈ S, 1 / (S.card : ℝ) * -(a * S.card * sn (h * w i)) =
        -(a * ∑ i ∈ S, sn (h * w i)) := by
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by field_simp
    rw [this]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hb ha.le)
  have h₂ : ∑ h : ZMod p, Real.exp (-(a * ball w h)) ≤
      ∑ x : ZMod p, Real.exp (-(a * S.card * sn x)) := by
    refine (sum_le_sum fun h _ => h₁ h).trans ?_
    rw [sum_comm]
    have (i : ι) (hi : i ∈ S) :
        ∑ h : ZMod p, 1 / (S.card : ℝ) * Real.exp (-(a * S.card * sn (h * w i))) =
          1 / (S.card : ℝ) * ∑ x : ZMod p, Real.exp (-(a * S.card * sn x)) := by
      rw [← mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.mulRight₀ (w i) (mem_filter.mp hi).2)
        (fun x => Real.exp (-(a * S.card * sn x)))
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hS'.ne', one_mul]
  refine h₂.trans ((theta_le (by positivity)).trans ?_)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  gcongr

/-- The atom bound of the rectangular test at an odd prime. -/
theorem atom_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℝ} (ha : 0 < a) {s : ℕ}
    (hs : 1 ≤ s) (l : ι → Fin 5 → ℝ) (hl : ∀ i, Mild a (l i)) (v : ι → ZMod p)
    (hv : s ≤ (univ.filter fun i => v i ≠ 0).card) :
    mass (weight l) (fun y => test v y = 0) ≤ 1 / p + 2 / Real.sqrt (a * s) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h₁ := mass_test_le_ball l hl v
  have h₂ := sum_exp_ball_le ha hs (fun i => 2 * v i) (by simpa [h2] using hv)
  have h₃ := h₁.trans h₂
  rw [← le_div_iff₀' hp'] at h₃
  refine h₃.trans_eq ?_
  field_simp

/-- The same bound for the vanishing of an integral combination. -/
theorem atom_int {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) (l : ι → Fin 5 → ℝ)
    (hl' : ∀ i, Law (l i)) (hl : ∀ i, Mild a (l i)) (u : ι → ℤ)
    (hu : s ≤ (univ.filter fun i => u i ≠ 0).card) :
    mass (weight l) (fun y => ∑ i, u i * val (y i) = 0) ≤ 2 / Real.sqrt (a * s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 3 + ∑ i, (u i).natAbs)
  have hp3 : 3 ≤ p := by omega
  have hres (i : ι) (hi : u i ≠ 0) : ((u i : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h₁ : p ≤ (u i).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp h)
    have h₂ : (u i).natAbs ≤ ∑ i, (u i).natAbs :=
      single_le_sum (f := fun i => (u i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have h₁ := atom_prime hp (by omega) ha hs l hl (fun i => ((u i : ℤ) : ZMod p))
    (hu.trans (card_le_card (monotone_filter_right _ fun i _ hi => hres i hi)))
  have h₂ : mass (weight l) (fun y => ∑ i, u i * val (y i) = 0) ≤
      mass (weight l) (fun y => test (fun i => ((u i : ℤ) : ZMod p)) y = 0) := by
    refine mass_mono (Law.weight hl').nonneg fun y hy => ?_
    have := congrArg (Int.cast : ℤ → ZMod p) hy
    simpa [test] using this
  have h₃ : 1 / (p : ℝ) ≤ ε := by
    have hNp : (N : ℝ) ≤ p := by exact_mod_cast (show N ≤ p by omega)
    rw [div_le_iff₀ (by exact_mod_cast hp.pos)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  linarith

end FiniteMath.SecondTerm
end
