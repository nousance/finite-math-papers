module

public import Review.DiagonalIdentitiesProof.Permute
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Exact identities for a prescribed diagonal

Companion to Paper 8 (Forbidding loops in a dense regular digraph), the displays (4), (5) and the three-row identity (12) of
Section 3.2, with the two facts on the singular values of T that stand before (5). A regular table is a binary m x n matrix
with d = δn ones in every row and e = δm ones in every column. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalIdentities
open Finset Matrix
open scoped Nat Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-! ## Column permutations -/

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The conditional expectation of X given E. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

namespace Aux
open _root_.DiagonalIdentities (g w)

lemma reg {m n d e : ℕ} {H : Fin m → Fin n → Bool} (h : Regular d e H) : _root_.DiagonalIdentities.Regular d e H := h

lemma inj_eq {m n : ℕ} (H : Fin m → Fin n → Bool) : inj H = _root_.DiagonalIdentities.inj H := rfl

lemma num {m n : ℕ} {P Q : (Fin m → Fin n → Bool) → Prop} {i1 : DecidablePred P} {i2 : DecidablePred Q} (h : ∀ H, P H ↔ Q H) :
    #(@Finset.filter _ P i1 univ) = #(@Finset.filter _ Q i2 univ) := by
  congr 1; ext H; rw [mem_filter, mem_filter, h]

end Aux

/-- R(H) = inj(H) / ((n)_m δ^m). -/
def R {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := inj H / (n.descFactorial m * density n d ^ m)

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- R(H) is the probability that a uniform column permutation gives Z, divided by δ^m. -/
theorem column_permutation {m n d : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) :
    R d H = (#{τ : Equiv.Perm (Fin n) | Prescribed π fun i j => H i (τ j)} : ℝ) / n ! / density n d ^ m := by
  have a : (#{τ : Equiv.Perm (Fin n) | Prescribed π fun i j => H i (τ j)} : ℝ) / n ! = inj H / n.descFactorial m := by
    convert _root_.DiagonalIdentities.fraction π.injective H <;> rfl
  unfold R
  rw [← div_div, ← a]

/-- M(F) = E[R | F] / E R for every F that is invariant under column permutations. -/
theorem permute {m n d e : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop)
    (hF : ∀ (τ : Equiv.Perm (Fin n)) H, F H → F fun i j => H i (τ j)) :
    pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F =
      mean m n d e F (R d) / mean m n d e (fun _ => True) (R d) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < density n d := by unfold density; have : (0 : ℝ) < d := by exact_mod_cast hd
                                        positivity
  have D0 : (0 : ℝ) < density n d ^ m := by positivity
  have f0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  -- the sum of R over an invariant event
  have total : ∀ E : (Fin m → Fin n → Bool) → Prop, (∀ (τ : Equiv.Perm (Fin n)) H, E H → E fun i j => H i (τ j)) →
      ∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, R d H =
        #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H ∧ Prescribed π H} / density n d ^ m := by
    intro E hE
    have a : ∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, #{τ : Equiv.Perm (Fin n) | Prescribed π fun i j => H i (τ j)} =
        n ! * #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H ∧ Prescribed π H} := by
      convert _root_.DiagonalIdentities.average (d := d) (e := e) π E hE <;> rfl
    have a' : (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H,
        (#{τ : Equiv.Perm (Fin n) | Prescribed π fun i j => H i (τ j)} : ℝ)) =
        n ! * #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H ∧ Prescribed π H} := by exact_mod_cast a
    rw [sum_congr rfl fun H _ => column_permutation (d := d) π H]
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← sum_mul, a']
    field_simp
  have t1 := total F hF
  have t2 := total (fun _ => True) fun _ _ _ => trivial
  unfold pr mean
  rw [t1, t2]
  rw [Aux.num (Q := fun H : Fin m → Fin n → Bool => Regular d e H ∧ Prescribed π H) (P := fun H => Regular d e H ∧ True ∧ Prescribed π H)
      (fun H => by simp),
    Aux.num (Q := fun H : Fin m → Fin n → Bool => Regular d e H) (P := fun H => Regular d e H ∧ True) (fun H => by simp)]
  generalize hx : (#{H : Fin m → Fin n → Bool | Regular d e H ∧ F H ∧ Prescribed π H} : ℝ) = x
  generalize (#{H : Fin m → Fin n → Bool | Regular d e H ∧ Prescribed π H} : ℝ) = y
  generalize (#{H : Fin m → Fin n → Bool | Regular d e H ∧ F H} : ℝ) = z
  generalize (#{H : Fin m → Fin n → Bool | Regular d e H} : ℝ) = N
  rcases eq_or_ne N 0 with h | h
  · simp [h]
  rcases eq_or_ne y 0 with h1 | h1
  · simp [h1]
  rcases eq_or_ne z 0 with h2 | h2
  · simp [h2]
  field_simp
  rw [← hx]

/-! ## The statistic that varies -/

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- T = W / (δn). -/
def T {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ := (density n d * n)⁻¹ • W d H

/-- The trace of (T T^t)^j, written τ_{2j} in the paper. -/
def tau {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (j : ℕ) : ℝ := ((T d H * (T d H)ᵀ) ^ j).trace

/-- Y = tr (W W^t)^2. -/
def Y {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := ((W d H * (W d H)ᵀ) ^ 2).trace

/-- v = a m / n with a = (1 - δ) / δ. -/
def v (m n d : ℕ) : ℝ := (1 - density n d) / density n d * m / n

/-- The number of columns in which rows i and j both have ones. -/
def common {m n : ℕ} (H : Fin m → Fin n → Bool) (i j : Fin m) : ℕ := #{l | H i l = true ∧ H j l = true}

/-- The squared singular values of T sum to v. -/
theorem tau_two {m n d e : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    tau d H 1 = v m n d := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have d0 : (d : ℝ) ≠ 0 := by positivity
  unfold tau T
  rw [pow_one, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
  have : (W d H * (W d H)ᵀ).trace = m * (d - (d : ℝ) ^ 2 / n) := by
    have e : ∀ i, (W d H * (W d H)ᵀ).diag i = d - (d : ℝ) ^ 2 / n := fun i =>
      (_root_.DiagonalIdentities.W_mul (density n d) H i i).trans (_root_.DiagonalIdentities.g_self (Aux.reg h) hn i)
    unfold Matrix.trace
    rw [sum_congr rfl fun i _ => e i]
    simp; ring
  rw [this]
  unfold v density
  simp only [smul_eq_mul]
  field_simp

/-- τ_4 = Y / (δn)^4. -/
theorem tau_four {m n d : ℕ} (H : Fin m → Fin n → Bool) : tau d H 2 = Y d H / (density n d * n) ^ 4 := by
  unfold tau T Y
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, trace_smul, smul_eq_mul, ← pow_two, ← pow_mul, inv_pow]
  ring

/-- Δ = τ_4 - v^2 / (m - 1) is the normalized sum of (c_ij - d (e - 1) / (m - 1))^2 over ordered pairs of rows. -/
theorem intersections {m n d e : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    tau d H 2 - v m n d ^ 2 / (m - 1) =
      1 / (density n d * n) ^ 4 * ∑ i, ∑ j with i ≠ j, ((common H i j : ℝ) - d * (e - 1) / (m - 1)) ^ 2 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have d0 : (d : ℝ) ≠ 0 := by positivity
  have m1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have k := _root_.DiagonalIdentities.intersections (Aux.reg h) hn hm
  have y : Y d H = ∑ i, ∑ j, _root_.DiagonalIdentities.g (d / n) H i j ^ 2 := _root_.DiagonalIdentities.trace_eq _ H
  rw [tau_four, y]
  unfold common
  rw [← k]
  unfold v density
  field_simp

/-! ## Three rows -/

/-- T_ijk = (A_ik - A_jk)^2 for A = W W^t. -/
def tripleT {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ :=
  ((W d H * (W d H)ᵀ) i k - (W d H * (W d H)ᵀ) j k) ^ 2

/-- D_ijk is the sum of W_kl^2 over the columns l where rows i and j differ. -/
def tripleD {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ := ∑ l with H i l ≠ H j l, W d H k l ^ 2

/-- Y_0, with s = δ(1 - δ) and s_0 = 1 - 2s. -/
def Y₀ (m n d : ℕ) : ℝ :=
  let s := density n d * (1 - density n d)
  let s₀ := 1 - 2 * s
  ((m : ℝ) ^ 2 * n ^ 2 * s ^ 2 + m ^ 2 * n * s * (m * s - s₀)) / (m - 1)

/-- The sum of T_ijk - D_ijk over i < j and k different from both is (m - 1)(Y - Y_0). -/
theorem triple_identity {m n d e : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    ∑ i, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, (tripleT d H i j k - tripleD d H i j k) =
      ((m : ℝ) - 1) * (Y d H - Y₀ m n d) := by
  have m1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have k := _root_.DiagonalIdentities.triples (Aux.reg h) hn rfl
  have y : Y d H = ∑ i, ∑ j, _root_.DiagonalIdentities.g (d / n) H i j ^ 2 := _root_.DiagonalIdentities.trace_eq _ H
  have t : ∀ i j k, tripleT d H i j k - tripleD d H i j k = _root_.DiagonalIdentities.F (d / n) H i j k := by
    intro i j k
    unfold tripleT
    rw [show ∀ i k, (W d H * (W d H)ᵀ) i k = _root_.DiagonalIdentities.g (d / n) H i k from
      fun i k => _root_.DiagonalIdentities.W_mul (density n d) H i k]
    rfl
  simp only [t]
  rw [k, y]
  unfold Y₀ density
  field_simp

end FiniteMath.Verification.DiagonalIdentities
