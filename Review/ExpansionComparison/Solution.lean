module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Fourier comparison after doubling the frequencies

The original atom has an exponential upper envelope at modulus Q.
The auxiliary atom has a lower envelope there with a factor of two
allowed for retaining just the even frequencies at the original modulus.
-/

namespace FiniteMath.Review.ExpansionIndex.Comparison

open scoped Pointwise Real
open Finset

private lemma sixteen_le_exp_four : (16 : ℝ) ≤ Real.exp 4 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num

private lemma compare_sums {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (f g : G → ℝ) (p : ℝ) (H : Finset G) (k : ℕ)
    (hp : 8 < p) (hupper : p ≤ ∑ x, f x)
    (hf : ∀ x, f x ≤ 1) (hg : ∀ x, 0 ≤ g x)
    (hfar : ∀ x ∉ H, 16 * f x ≤ g x)
    (hnear : ∀ x ∈ k • H, 1 / 2 ≤ g x)
    (hk : 96 ≤ k) (hvol : 2 < H.card → k / 3 * H.card ≤ (k • H).card) :
    8 * p ≤ ∑ x, g x := by
  have sum_le (S : Finset G) : ∑ x ∈ S, g x ≤ ∑ x, g x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => hg x
  by_cases h : p / 2 ≤ ∑ x ∈ Hᶜ, f x
  · calc
      _ ≤ 16 * ∑ x ∈ Hᶜ, f x := by linarith only [h]
      _ ≤ ∑ x ∈ Hᶜ, g x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x hx => hfar x (mem_compl.mp hx)
      _ ≤ _ := sum_le _
  · have hmass : ∑ x ∈ H, f x ≤ (H.card : ℝ) := by
      simpa using (Finset.sum_le_sum (s := H) fun x _ => hf x)
    rw [← Finset.sum_add_sum_compl H] at hupper
    have hlarge : p / 2 < (H.card : ℝ) := by linarith only [h, hmass, hupper]
    have hcard : 2 < H.card := by
      have : (2 : ℝ) < H.card := by linarith only [hlarge, hp]
      exact_mod_cast this
    have hgrowth : 32 * H.card ≤ (k • H).card :=
      (Nat.mul_le_mul_right H.card (show 32 ≤ k / 3 by omega)).trans (hvol hcard)
    have hreal : 32 * (H.card : ℝ) ≤ ((k • H).card : ℝ) := by exact_mod_cast hgrowth
    calc
      _ ≤ ((k • H).card : ℝ) * (1 / 2) := by linarith only [hreal, hlarge]
      _ = ∑ _x ∈ k • H, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ x ∈ k • H, g x := Finset.sum_le_sum hnear
      _ ≤ _ := sum_le _

/-- At the doubled frequency modulus Q = q / gcd(2,q), an upper envelope
for P and a lower envelope for L imply L ≥ 4P. The two finite sumset
hypotheses are the energy and volume estimates on the ball of radius
squared 16. The exponent constant c can be taken to be 2βπ². -/
theorem fourier_comparison {q Q : ℕ} [NeZero q] [NeZero Q]
    (hQ : Q = q / Nat.gcd 2 q)
    (s : ZMod Q → ℝ) (hs : ∀ x, 0 ≤ s x) (H : Finset (ZMod Q))
    (hH : ∀ x, x ∈ H ↔ s x ≤ 16) (k : ℕ) (hk : 96 ≤ k)
    (henergy : ∀ x ∈ k • H, s x ≤ (k : ℝ) ^ 2 * 16)
    (hvol : 2 < H.card → k / 3 * H.card ≤ (k • H).card)
    (P L c : ℝ) (hc : 0 ≤ c) (hcsmall : c ≤ 1 / 4)
    (hclog : c * ((k : ℝ) ^ 2 * 16) ≤ Real.log 2)
    (hP : 16 / (q : ℝ) < P)
    (hupper : P ≤ (∑ x, Real.exp (-s x / 2)) / (Q : ℝ))
    (hlower : (∑ x, Real.exp (-c * s x)) / (2 * (Q : ℝ)) ≤ L) :
    4 * P ≤ L := by
  have hq : q ≤ 2 * Q := by
    rw [hQ]
    calc
      _ = Nat.gcd 2 q * (q / Nat.gcd 2 q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 q)).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.gcd_le_left q (by decide))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hp : 8 < (Q : ℝ) * P := by
    have hpos := (div_pos (show (0 : ℝ) < 16 by norm_num) hqpos).trans hP
    have hq' : (q : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq
    linarith only [(div_lt_iff₀ hqpos).mp hP, mul_le_mul_of_nonneg_left hq' hpos.le]
  have hm : (Q : ℝ) * P ≤ ∑ x, Real.exp (-s x / 2) := by
    rw [mul_comm]
    exact (le_div_iff₀ hQpos).mp hupper
  have hf (x : ZMod Q) : Real.exp (-s x / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hs x])
  have hfar (x : ZMod Q) (hx : x ∉ H) : 16 * Real.exp (-s x / 2) ≤ Real.exp (-c * s x) := by
    have hx' : 16 < s x := lt_of_not_ge (mt (hH x).mpr hx)
    calc
      _ ≤ Real.exp 4 * Real.exp (-s x / 2) :=
        mul_le_mul_of_nonneg_right sixteen_le_exp_four (Real.exp_pos _).le
      _ = Real.exp (4 + -s x / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith only [hx', mul_le_mul_of_nonneg_right hcsmall (hs x)])
  have hnear (x : ZMod Q) (hx : x ∈ k • H) : 1 / 2 ≤ Real.exp (-c * s x) := by
    calc
      _ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith only [hclog, mul_le_mul_of_nonneg_left (henergy x hx) hc])
  have hcomp := compare_sums (fun x => Real.exp (-s x / 2)) (fun x => Real.exp (-c * s x))
    _ H k hp hm hf (fun x => (Real.exp_pos _).le) hfar hnear hk hvol
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * Q by positivity)
  linarith only [hcomp, (div_le_iff₀ (by positivity)).mp hlower]

#print axioms fourier_comparison

end FiniteMath.Review.ExpansionIndex.Comparison
