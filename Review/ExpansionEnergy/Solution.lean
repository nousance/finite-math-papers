module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

/-!
# Small subgroups in a ball of low torus energy

For a residue x modulo Q, the norm of its image under ZMod.toAddCircle
is the distance from the real number x / Q to the nearest integer.
-/

namespace FiniteMath.Review.ExpansionIndex.Energy

open scoped Pointwise Real
open Finset

variable {Q : ℕ} [NeZero Q]

private lemma one_sub_re_le (x : ZMod Q) :
    1 - (ZMod.stdAddChar x).re ≤ 2 * π ^ 2 * ‖ZMod.toAddCircle x‖ ^ 2 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ZMod.toAddCircle_apply, UnitAddCircle.norm_eq, sq_abs]
  let t : ℝ := x.val / (Q : ℝ)
  have h := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (t - ↑(round t)))
  rw [show 2 * π * (t - ↑(round t)) = 2 * π * t - ↑(round t) * (2 * π) by ring,
    Real.cos_sub_int_mul_two_pi] at h
  change 1 - Real.cos (2 * π * t) ≤ 2 * π ^ 2 * (t - ↑(round t)) ^ 2
  linarith only [h]

private lemma coordinate_bound (K : AddSubgroup (ZMod Q)) [Fintype K] (a : ℤ)
    (ha : ¬ (Nat.card K : ℤ) ∣ a) :
    (Fintype.card K : ℝ) ≤ 2 * π ^ 2 * ∑ x : K,
      ‖ZMod.toAddCircle ((x : ZMod Q) * (a : ZMod Q))‖ ^ 2 := by
  let ψ : AddChar K ℂ := ZMod.stdAddChar.compAddMonoidHom
    ((AddMonoidHom.mulRight (a : ZMod Q)).comp K.subtype)
  -- A generator of K has order exactly the modulus of the reduced coefficient.
  have hψ : ψ ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := IsAddCyclic.exists_ofOrder_eq_natCard (α := K)
    apply ha
    rw [← hx, addOrderOf_dvd_iff_zsmul_eq_zero]
    apply Subtype.ext
    change a • (x : ZMod Q) = 0
    rw [zsmul_eq_mul']
    apply ZMod.injective_stdAddChar
    change ψ x = ZMod.stdAddChar (0 : ZMod Q)
    rw [h, AddChar.zero_apply, AddChar.map_zero_eq_one]
  have hz : ∑ x : K, (ψ x).re = 0 := by
    rw [← Complex.re_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr hψ, Complex.zero_re]
  calc
    _ = ∑ x : K, (1 - (ψ x).re) := by simp [Finset.sum_sub_distrib, hz]
    _ ≤ ∑ x : K, 2 * π ^ 2 * ‖ZMod.toAddCircle ((x : ZMod Q) * (a : ZMod Q))‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => one_sub_re_le _
    _ = _ := by rw [Finset.mul_sum]

variable {ι : Type*} [Fintype ι]

/-- A subgroup whose squared torus distances have sum at most R at every
frequency forces small support after reduction modulo the subgroup order. -/
theorem card_support_le_of_energy (v : ι → ℤ) (K : AddSubgroup (ZMod Q)) (R : ℝ)
    (henergy : ∀ x ∈ K, ∑ i, ‖ZMod.toAddCircle (x * (v i : ZMod Q))‖ ^ 2 ≤ R) :
    ((univ.filter fun i => ¬ (Nat.card K : ℤ) ∣ v i).card : ℝ) ≤ 2 * π ^ 2 * R := by
  classical
  let _ := Fintype.ofFinite K
  let S := univ.filter fun i => ¬ (Nat.card K : ℤ) ∣ v i
  let E (i : ι) (x : K) := ‖ZMod.toAddCircle ((x : ZMod Q) * (v i : ZMod Q))‖ ^ 2
  have hk : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  apply le_of_mul_le_mul_right _ hk
  calc
    (S.card : ℝ) * Fintype.card K = ∑ _i ∈ S, (Fintype.card K : ℝ) := by simp
    _ ≤ ∑ i ∈ S, 2 * π ^ 2 * ∑ x : K, E i x :=
      Finset.sum_le_sum fun i hi => coordinate_bound K (v i) (mem_filter.mp hi).2
    _ = 2 * π ^ 2 * ∑ x : K, ∑ i ∈ S, E i x := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * π ^ 2 * ∑ _x : K, R := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun x _ => ?_
      apply le_trans _ (henergy x x.property)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => sq_nonneg _
    _ = 2 * π ^ 2 * R * Fintype.card K := by simp; ring

/-- The full energy ball is symmetric and contains zero. -/
theorem energy_ball_zero_mem_neg_eq (v : ι → ℤ) (H : Finset (ZMod Q)) (R : ℝ)
    (hR : 0 ≤ R)
    (hH : ∀ x, x ∈ H ↔ ∑ i, ‖ZMod.toAddCircle (x * (v i : ZMod Q))‖ ^ 2 ≤ R) :
    0 ∈ H ∧ -H = H := by
  constructor
  · apply (hH 0).mpr
    simpa using hR
  · ext x
    rw [Finset.mem_neg', hH, hH]
    simp [neg_mul]

/-- The energy of a k-fold sum of frequencies from the ball of radius
squared R is at most k squared times R. -/
theorem energy_le_on_sumset (v : ι → ℤ) (H : Finset (ZMod Q)) (R : ℝ)
    (hball : ∀ x ∈ H, ∑ i, ‖ZMod.toAddCircle (x * (v i : ZMod Q))‖ ^ 2 ≤ R)
    (k : ℕ) :
    ∀ x ∈ k • H, ∑ i, ‖ZMod.toAddCircle (x * (v i : ZMod Q))‖ ^ 2 ≤ (k : ℝ) ^ 2 * R := by
  induction k with
  | zero =>
    intro z hz
    have hz' : z = 0 := by simpa using hz
    simp [hz']
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simpa using hball
    intro z hz
    rw [succ_nsmul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
    let f (x : ZMod Q) (i : ι) := ‖ZMod.toAddCircle (x * (v i : ZMod Q))‖ ^ 2
    -- The algebraic slack after the triangle inequality is the square of a - j*b.
    have hstep (i : ι) :
        (j : ℝ) * f (x + y) i ≤ (j + 1 : ℝ) * (f x i + j * f y i) := by
      unfold f
      rw [add_mul, map_add]
      let a := ZMod.toAddCircle (x * (v i : ZMod Q))
      let b := ZMod.toAddCircle (y * (v i : ZMod Q))
      calc
        _ ≤ j * (‖a‖ + ‖b‖) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2) hj'.le
        _ ≤ (j + 1 : ℝ) * (‖a‖ ^ 2 + j * ‖b‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖a‖ - j * ‖b‖)]
    have hsum := Finset.sum_le_sum (s := univ) fun i _ => hstep i
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    apply le_of_mul_le_mul_left _ hj'
    refine hsum.trans ?_
    calc
      _ ≤ (j + 1 : ℝ) * ((j : ℝ) ^ 2 * R + (j : ℝ) * R) :=
        mul_le_mul_of_nonneg_left (add_le_add (ih x hx)
          (mul_le_mul_of_nonneg_left (hball y hy) hj'.le)) (by positivity)
      _ = _ := by push_cast; ring

/-- Suppose reductions to divisors of q have no primitive annihilators of
order greater than two on at most the indicated number of coordinates.
If the original primitive relation v annihilates every column of A modulo q,
the k-fold sumset of any low-energy frequency set at a divisor Q of q
contains no additive subgroup of order greater than two. -/
theorem card_subgroup_le_two_of_sparse_exclusion {κ : Type*}
    (A : ι → κ → ℤ) (v : ι → ℤ) (q : ℕ) (hQ : Q ∣ q)
    (hprim : ∃ c : ι → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1)
    (hann : ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j)
    (H : Finset (ZMod Q)) (R : ℝ) (k : ℕ)
    (hball : ∀ x ∈ H, ∑ i, ‖ZMod.toAddCircle (x * (v i : ZMod Q))‖ ^ 2 ≤ R)
    (hsparse : ∀ d : ℕ, d ∣ q → 2 < d → ∀ w : ι → ℤ,
      (∃ c : ι → ℤ, (d : ℤ) ∣ (∑ i, w i * c i) - 1) →
      (∀ j, (d : ℤ) ∣ ∑ i, w i * A i j) →
      ⌈2 * π ^ 2 * ((k : ℝ) ^ 2 * R)⌉₊ < (univ.filter fun i => ¬ (d : ℤ) ∣ w i).card) :
    ∀ K : AddSubgroup (ZMod Q), (K : Set (ZMod Q)) ⊆ ↑(k • H) → Nat.card K ≤ 2 := by
  intro K hK
  by_contra! hlarge
  have hdQ := K.card_addSubgroup_dvd_card
  rw [Nat.card_zmod] at hdQ
  have hdq := hdQ.trans hQ
  have hdq' : (Nat.card K : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hdq
  obtain ⟨c, hc⟩ := hprim
  have hmany := hsparse _ hdq hlarge v ⟨c, hdq'.trans hc⟩ fun j => hdq'.trans (hann j)
  have hfew := card_support_le_of_energy v K ((k : ℝ) ^ 2 * R)
    fun x hx => energy_le_on_sumset v H R hball k x (hK hx)
  exact (not_le.mpr hmany) (Nat.cast_le.mp (hfew.trans (Nat.le_ceil _)))

#print axioms card_support_le_of_energy
#print axioms energy_ball_zero_mem_neg_eq
#print axioms energy_le_on_sumset
#print axioms card_subgroup_le_two_of_sparse_exclusion

end FiniteMath.Review.ExpansionIndex.Energy
