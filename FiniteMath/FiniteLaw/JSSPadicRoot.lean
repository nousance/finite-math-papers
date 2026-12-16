module

public import FiniteMath.FiniteLaw.JSSPolynomialPrime
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

/-!
# Large primes admitting a p-adic root

Clear denominators in a rational polynomial and in its separability identity.
Avoiding one nonzero integer ensures the roots obtained from Schur's argument are
simple. Hensel's lemma then gives an actual root, independently of any matrix.
-/

namespace JSS

open Polynomial
open scoped nonZeroDivisors

private theorem clear_denominator (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (d : ℤ), d ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (d : ℚ) * p := by
  obtain ⟨d, hd, h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ p
  refine ⟨_, d, nonZeroDivisors.ne_zero hd, h.trans ?_⟩
  rw [zsmul_eq_mul, map_intCast]

/-- After clearing denominators a Bézout relation over the rationals becomes
a relation with a fixed nonzero integer on the right. -/
private theorem bezout_integer (p : ℚ[X]) (hs : p.Separable)
    (P : ℤ[X]) (d : ℤ) (hd : d ≠ 0)
    (hP : P.map (algebraMap ℤ ℚ) = C (d : ℚ) * p) :
    ∃ (A B : ℤ[X]) (c : ℤ), c ≠ 0 ∧ A * P + B * P.derivative = C c := by
  obtain ⟨u, v, huv⟩ := (separable_def p).mp hs
  obtain ⟨U, a, ha, hU⟩ := clear_denominator u
  obtain ⟨V, b, hb, hV⟩ := clear_denominator v
  refine ⟨C b * U, C a * V, a*b*d, mul_ne_zero (mul_ne_zero ha hb) hd, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective _ _)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hP,
    derivative_C_mul, hU, hV, _root_.map_mul]
  change C (b : ℚ) * (C (a : ℚ) * u) * (C (d : ℚ) * p) +
    C (a : ℚ) * (C (b : ℚ) * v) * (C (d : ℚ) * p.derivative) =
      C (a : ℚ) * C (b : ℚ) * C (d : ℚ)
  calc
    _ = C (a : ℚ) * C (b : ℚ) * C (d : ℚ) * (u * p + v * p.derivative) := by ring
    _ = _ := by rw [huv, mul_one]

private theorem cast_eval_padic (q : ℕ) [Fact q.Prime] (P : ℤ[X]) (x : ℤ) :
    P.aeval (x : ℤ_[q]) = ((eval x P : ℤ) : ℤ_[q]) :=
  eval₂_at_apply (algebraMap ℤ ℤ_[q]) x

/-- A simple residue root of an integer polynomial lifts to the p-adic integers. -/
theorem lift_simple_root (q : ℕ) [Fact q.Prime] (P : ℤ[X]) (x : ℤ)
    (h : (q : ℤ) ∣ P.eval x) (h' : ¬ (q : ℤ) ∣ P.derivative.eval x) :
    ∃ z : ℤ_[q], P.aeval z = 0 := by
  have hsmall : ‖P.aeval (x : ℤ_[q])‖ < 1 := by
    rw [cast_eval_padic, PadicInt.norm_intCast_lt_one_iff]
    exact h
  have hunit : ‖P.derivative.aeval (x : ℤ_[q])‖ = 1 := by
    apply (PadicInt.norm_le_one _).antisymm
    rw [← not_lt, cast_eval_padic, PadicInt.norm_intCast_lt_one_iff]
    exact h'
  obtain ⟨z, hz, _⟩ := hensels_lemma (F := P) (a := (x : ℤ_[q]))
    (by rw [hunit, one_pow]; exact hsmall)
  exact ⟨z, hz⟩

/-- There are arbitrarily large primes for which a nonconstant separable
rational polynomial has a root in the corresponding p-adic field. -/
theorem exists_large_padic_root (p : ℚ[X]) (hs : p.Separable) (hp : p.natDegree ≠ 0)
    (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧ ∃ z : ℚ_[q], p.aeval z = 0 := by
  obtain ⟨P, d, hd, hP⟩ := clear_denominator p
  obtain ⟨A, B, c, hc, hbez⟩ := bezout_integer p hs P d hd hP
  have hnc : P.natDegree ≠ 0 := by
    have hle := Polynomial.natDegree_map_le (p := P) (f := algebraMap ℤ ℚ)
    rw [hP, natDegree_C_mul (Int.cast_ne_zero.mpr hd)] at hle
    exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hp) hle)
  obtain ⟨q, hq, hbig, x, hx⟩ :=
    exists_large_prime_dvd_eval P hnc (max bound c.natAbs)
  have hder : ¬ (q : ℤ) ∣ P.derivative.eval x := by
    intro h
    have hc' : (q : ℤ) ∣ c := by
      have he := congrArg (Polynomial.eval x) hbez
      rw [eval_add, eval_mul, eval_mul, eval_C] at he
      rw [← he]
      exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right h _)
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hc) (max_lt_iff.mp hbig).2
      (Int.ofNat_dvd_left.mp hc')
  have hfact : Fact q.Prime := ⟨hq⟩
  obtain ⟨z, hz⟩ := lift_simple_root q P x hx hder
  refine ⟨q, hfact, (max_lt_iff.mp hbig).1, algebraMap ℤ_[q] ℚ_[q] z, ?_⟩
  have hz' : (P.map (algebraMap ℤ ℚ)).aeval (algebraMap ℤ_[q] ℚ_[q] z) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  rw [hP, _root_.map_mul, aeval_C] at hz'
  exact (mul_eq_zero.mp hz').resolve_left ((_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hd))

end JSS
