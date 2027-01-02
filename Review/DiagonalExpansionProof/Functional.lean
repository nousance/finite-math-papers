module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The formal Gaussian functional

L(p) is the power series Σ_k z^k (Δ^k p)(0) / k! with Δ = ½ Σ Q_ij ∂_i ∂_j. It satisfies Stein's identity
L(w_i p) = z Σ_j Q_ij L(∂_j p). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset MvPolynomial
open scoped Nat

variable {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)

/-- Δ = ½ Σ Q_ij ∂_i ∂_j. -/
def lap : Module.End ℝ (MvPolynomial V ℝ) :=
  (1 / 2 : ℝ) • ∑ i, ∑ j, Q i j • ((pderiv i : Derivation ℝ _ _).toLinearMap ∘ₗ (pderiv j : Derivation ℝ _ _).toLinearMap)

theorem lap_apply (p : MvPolynomial V ℝ) : lap Q p = (1 / 2 : ℝ) • ∑ i, ∑ j, Q i j • pderiv i (pderiv j p) := by
  simp [lap, LinearMap.sum_apply]

/-- Partial derivatives commute. -/
theorem pd_comm (i j : V) (p : MvPolynomial V ℝ) : pderiv i (pderiv j p) = pderiv j (pderiv i p) :=
  pderiv_comm i j p

theorem lap_pd (i : V) (p : MvPolynomial V ℝ) : lap Q (pderiv i p) = pderiv i (lap Q p) := by
  rw [lap_apply, lap_apply, Derivation.map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Derivation.map_smul, pd_comm b i, pd_comm a i]

theorem lap_X_mul (hQ : ∀ i j, Q i j = Q j i) (i : V) (p : MvPolynomial V ℝ) :
    lap Q (X i * p) = X i * lap Q p + ∑ j, Q i j • pderiv j p := by
  have h1 : ∀ a b, pderiv a (pderiv b (X i * p)) =
      X i * pderiv a (pderiv b p) + (if a = i then pderiv b p else 0) + (if b = i then pderiv a p else 0) := by
    intro a b
    have e : ∀ c (q : MvPolynomial V ℝ), pderiv c (X i * q) = X i * pderiv c q + (if c = i then q else 0) := by
      intro c q
      rw [Derivation.leibniz]
      rcases eq_or_ne c i with rfl | h
      · simp
      · simp [pderiv_X_of_ne h.symm, h]
    rw [e, map_add, e, add_assoc, add_assoc]
    congr 1
    split_ifs <;> simp
  simp only [lap_apply, h1, smul_add, sum_add_distrib, mul_smul_comm, mul_sum]
  rw [add_assoc, ← smul_add]
  congr 1
  have h2 : (∑ a, ∑ b, Q a b • (if a = i then pderiv b p else 0)) = ∑ j, Q i j • pderiv j p := by
    rw [sum_eq_single i (by intro a _ h; simp [h]) (by simp)]
    simp
  have h3 : (∑ a, ∑ b, Q a b • (if b = i then pderiv a p else 0)) = ∑ j, Q i j • pderiv j p := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single i (by intro b _ h; simp [h]) (by simp), if_pos rfl, hQ a i]
  rw [h2, h3, ← two_smul ℝ, smul_smul]
  norm_num

theorem pow_pd (i : V) (k : ℕ) (p : MvPolynomial V ℝ) : (lap Q ^ k) (pderiv i p) = pderiv i ((lap Q ^ k) p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, lap_pd]; rfl

theorem pow_X_mul (hQ : ∀ i j, Q i j = Q j i) (i : V) (k : ℕ) (p : MvPolynomial V ℝ) :
    (lap Q ^ (k + 1)) (X i * p) = X i * (lap Q ^ (k + 1)) p + ((k : ℝ) + 1) • ∑ j, Q i j • pderiv j ((lap Q ^ k) p) := by
  induction k generalizing p with
  | zero => simp [lap_X_mul Q hQ]
  | succ k ih =>
    rw [pow_succ (lap Q) (k + 1), Module.End.mul_apply, lap_X_mul Q hQ, map_add, ih, map_sum]
    have h : ∀ j, (lap Q ^ (k + 1)) (Q i j • pderiv j p) = Q i j • pderiv j ((lap Q ^ (k + 1)) p) := by
      intro j; rw [map_smul, pow_pd]
    have h' : (lap Q ^ k) (lap Q p) = (lap Q ^ (k + 1)) p := by rw [pow_succ]; rfl
    have h'' : (lap Q ^ (k + 1)) (lap Q p) = (lap Q ^ (k + 1 + 1)) p := by rw [pow_succ _ (k + 1)]; rfl
    simp only [h, h', h'', Module.End.mul_apply]
    push_cast
    module

/-- The Gaussian functional. -/
def L (p : MvPolynomial V ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => (k ! : ℝ)⁻¹ * constantCoeff ((lap Q ^ k) p)

@[simp] theorem coeff_L (k : ℕ) (p : MvPolynomial V ℝ) :
    PowerSeries.coeff k (L Q p) = (k ! : ℝ)⁻¹ * constantCoeff ((lap Q ^ k) p) := PowerSeries.coeff_mk _ _

theorem L_add (p q : MvPolynomial V ℝ) : L Q (p + q) = L Q p + L Q q := by
  ext k; simp [mul_add]

theorem L_smul (c : ℝ) (p : MvPolynomial V ℝ) : L Q (c • p) = c • L Q p := by
  ext k; simp [MvPolynomial.constantCoeff_smul]; ring

theorem L_zero : L Q (0 : MvPolynomial V ℝ) = 0 := by
  ext k; simp

theorem L_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial V ℝ) : L Q (∑ i ∈ s, f i) = ∑ i ∈ s, L Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, L_add, ih]

theorem stein_zero (i : V) (p : MvPolynomial V ℝ) : PowerSeries.coeff 0 (L Q (X i * p)) = 0 := by
  simp

theorem stein_succ (hQ : ∀ i j, Q i j = Q j i) (i : V) (p : MvPolynomial V ℝ) (k : ℕ) :
    PowerSeries.coeff (k + 1) (L Q (X i * p)) = ∑ j, Q i j * PowerSeries.coeff k (L Q (pderiv j p)) := by
  simp only [coeff_L, pow_X_mul Q hQ, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, MvPolynomial.constantCoeff_smul, smul_eq_mul,
    map_sum, pow_pd, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Stein's identity. -/
theorem stein (hQ : ∀ i j, Q i j = Q j i) (i : V) (p : MvPolynomial V ℝ) :
    L Q (X i * p) = PowerSeries.X * ∑ j, Q i j • L Q (pderiv j p) := by
  ext k
  cases k with
  | zero => simp
  | succ k => rw [stein_succ Q hQ, PowerSeries.coeff_succ_X_mul]; simp only [map_sum, map_smul, smul_eq_mul]

/-- Euler's operator z d/dz on power series. -/
def D (f : PowerSeries ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => (k : ℝ) * PowerSeries.coeff k f

@[simp] theorem coeff_D (k : ℕ) (f : PowerSeries ℝ) : PowerSeries.coeff k (D f) = k * PowerSeries.coeff k f :=
  PowerSeries.coeff_mk _ _

/-- z d/dz L(p) = ½ Σ L(w_i ∂_i p). -/
theorem euler (hQ : ∀ i j, Q i j = Q j i) (p : MvPolynomial V ℝ) :
    D (L Q p) = (1 / 2 : ℝ) • ∑ i, L Q (X i * pderiv i p) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    simp only [coeff_D, map_smul, map_sum, stein_succ Q hQ, smul_eq_mul]
    simp only [coeff_L]
    rw [show (lap Q ^ (k + 1)) p = (lap Q ^ k) (lap Q p) by rw [pow_succ]; rfl, lap_apply]
    simp only [map_smul, map_sum, MvPolynomial.constantCoeff_smul, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pd_comm j i, Nat.factorial_succ]
    push_cast
    field_simp

end DiagonalExpansion
