module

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

/-- R(H) = inj(H) / ((n)_m δ^m). -/
def R {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := inj H / (n.descFactorial m * density n d ^ m)

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- R(H) is the probability that a uniform column permutation gives Z, divided by δ^m. -/
theorem column_permutation {m n d : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) :
    R d H = (#{τ : Equiv.Perm (Fin n) | Prescribed π fun i j => H i (τ j)} : ℝ) / n ! / density n d ^ m := by
  sorry

/-- M(F) = E[R | F] / E R for every F that is invariant under column permutations. -/
theorem permute {m n d e : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop)
    (hF : ∀ (τ : Equiv.Perm (Fin n)) H, F H → F fun i j => H i (τ j)) :
    pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F =
      mean m n d e F (R d) / mean m n d e (fun _ => True) (R d) := by
  sorry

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
  sorry

/-- τ_4 = Y / (δn)^4. -/
theorem tau_four {m n d : ℕ} (H : Fin m → Fin n → Bool) : tau d H 2 = Y d H / (density n d * n) ^ 4 := by
  sorry

/-- Δ = τ_4 - v^2 / (m - 1) is the normalized sum of (c_ij - d (e - 1) / (m - 1))^2 over ordered pairs of rows. -/
theorem intersections {m n d e : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    tau d H 2 - v m n d ^ 2 / (m - 1) =
      1 / (density n d * n) ^ 4 * ∑ i, ∑ j with i ≠ j, ((common H i j : ℝ) - d * (e - 1) / (m - 1)) ^ 2 := by
  sorry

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
  sorry

end FiniteMath.Verification.DiagonalIdentities
