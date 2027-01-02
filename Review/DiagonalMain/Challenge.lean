module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The effect of a prescribed diagonal on an invariant event

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Theorem 1.1. A regular table is a binary m x n matrix with
d = δn ones in every row and e = δm ones in every column, chosen uniformly, with 1 ≤ m ≤ n and η ≤ δ ≤ 1 - η. F is an event of
probability e^(-L) > 0 that is invariant under column permutations and Z prescribes a one in m fixed positions, one per row in
distinct columns. The Hanson-Wright inequality, a cited theorem, is an explicit hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalMain
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- a = (1 - δ) / δ. -/
def a (n d : ℕ) : ℝ := (1 - density n d) / density n d

/-- v = a m / n. -/
def v (m n d : ℕ) : ℝ := a n d * m / n

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- F is invariant under column permutations. -/
def Invariant {m n : ℕ} (F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  ∀ (τ : Equiv.Perm (Fin n)) (H : Fin m → Fin n → Bool), F H → F fun i j => H i (τ j)

/-- M(F) = pr(F | Z) / pr(F). -/
def M {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- Theorem 1.1, display (transfer): M(F) = 1 + O(m (1+L)^(1/2)/n^3 + L/n^3 + L^2/n^4) for L ≤ κ n^2, where κ and the constant
depend only on η. This contains the uniform statement for L = o(n^2). -/
theorem transfer (hw : HansonWrightStatement) (η : ℝ) (hη : 0 < η) : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop), Invariant F →
    ∀ L : ℝ, pr m n d e F = Real.exp (-L) → L ≤ κ * n ^ 2 →
      |M d e π F - 1| ≤ C * (m * Real.sqrt (1 + L) / n ^ 3 + L / n ^ 3 + L ^ 2 / n ^ 4) := by
  sorry

/-- Theorem 1.1, display (floor): M(F) ≥ 1 - v^2/(4n) - O(m/n^3) for every nonempty F, without a restriction on its probability. -/
theorem floor (hw : HansonWrightStatement) (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop), Invariant F →
    (∃ H, Regular d e H ∧ F H) → 1 - v m n d ^ 2 / (4 * n) - C * (m / n ^ 3) ≤ M d e π F := by
  sorry

end FiniteMath.Verification.DiagonalMain
