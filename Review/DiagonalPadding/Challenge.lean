module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Injections as a permanent

Companion to Paper 8 (Forbidding loops in a dense regular digraph), the display in Appendix A that turns R(H) into the
normalized permanent of a square matrix: T = (H - δJ) / (δn) is padded with n - m zero rows. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalPadding
open Finset Matrix
open scoped Nat Classical

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- R(H) = inj(H) / ((n)_m δ^m). -/
def R {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := inj H / (n.descFactorial m * density n d ^ m)

/-- T = (H - δJ) / (δn) in the first m rows and zero in the others. -/
def T {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : (i : ℕ) < m then ((if H ⟨i, h⟩ j then 1 else 0) - density n d) / (density n d * n) else 0

/-- The permanent. -/
def per {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ τ : Equiv.Perm (Fin n), ∏ i, C i (τ i)

/-- 𝒫(z) = n^n per(P + z T) / n! with P = J / n. -/
def normalized {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  (n : ℝ) ^ n / n ! * per (Matrix.of (fun _ _ => 1 / (n : ℝ)) + z • T)

/-- 𝒫(1) = R(H). -/
theorem padding {m n d : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) : normalized (T d H) 1 = R d H := by
  sorry

end FiniteMath.Verification.DiagonalPadding
