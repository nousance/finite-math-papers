module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.DiagonalLogProof.Main

@[expose] public section

/-! # The logarithm of the normalized number of injections

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Lemma 2.2 (det-form). A regular table is a binary m x n
matrix with d = δn ones in every row and e = δm ones in every column, 1 ≤ m ≤ n and η ≤ δ ≤ 1 - η. The matrix norm is the
operator norm for the Euclidean norm. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalLog
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- R(H) = inj(H) / ((n)_m δ^m). -/
def R {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := inj H / (n.descFactorial m * density n d ^ m)

/-- T = (H - δJ) / (δn). -/
def T {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  (density n d * n)⁻¹ • Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- τ_{2j} = tr (T T^t)^j. -/
def tau {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (j : ℕ) : ℝ := ((T d H * (T d H)ᵀ) ^ j).trace

/-- a = (1 - δ) / δ. -/
def a (n d : ℕ) : ℝ := (1 - density n d) / density n d

/-- v = a m / n. -/
def v (m n d : ℕ) : ℝ := a n d * m / n

/-- G = det(1 - T T^t)^(-1/2). -/
def G {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := (1 - T d H * (T d H)ᵀ).det ^ (-(1 / 2) : ℝ)

/-- b = v/2 - v (2 + a + 3v) / (12 n). -/
def b (m n d : ℕ) : ℝ := v m n d / 2 - v m n d * (2 + a n d + 3 * v m n d) / (12 * n)

/-- Lemma 2.2, display (cycle-log): log R(H) = b + log G - v/2 + O(m/n^3 + τ_4/n) with a constant that depends only on η and ρ.
R(H) and G are positive, so the logarithms are those of positive numbers. -/
theorem cycle_log (η ρ : ℝ) (hη : 0 < η) (hρ : ρ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H : Fin m → Fin n → Bool, Regular d e H → ‖T d H‖ ≤ ρ →
      0 < R d H ∧ 0 < G d H ∧
      |Real.log (R d H) - (b m n d + Real.log (G d H) - v m n d / 2)| ≤ C * (m / n ^ 3 + tau d H 2 / n) := by
  obtain ⟨C, C0, h⟩ := _root_.DiagonalLog.det_form hη hρ
  refine ⟨C, C0, fun m n d e hm hmn h1 h2 H hH hT => ?_⟩
  obtain ⟨r0, b⟩ := h m n d e hm hmn h1 h2 H hH hT
  have hn := hm.trans hmn
  have g := _root_.DiagonalLog.logG (ρ := max ρ (1 / 2)) (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_lt hρ (by norm_num))
    hmn hn (_root_.DiagonalLog.pos_d hη h1) H hH (hT.trans (le_max_left _ _))
  refine ⟨r0, g.1, ?_⟩
  have e : Real.log (R d H) - (FiniteMath.Verification.DiagonalLog.b m n d + Real.log (G d H) - v m n d / 2) =
      Real.log (R d H) - Real.log (G d H) + v m n d * (2 + a n d + 3 * v m n d) / (12 * n) := by
    unfold FiniteMath.Verification.DiagonalLog.b; ring
  rw [e]; exact b

/-- Lemma 2.2, last sentence: log G = v/2 + τ_4/4 + O(τ_6) with a nonnegative remainder and a constant that depends only on ρ. -/
theorem log_G (ρ : ℝ) (hρ : ρ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n → 1 ≤ d →
    ∀ H : Fin m → Fin n → Bool, Regular d e H → ‖T d H‖ ≤ ρ →
      0 ≤ Real.log (G d H) - (v m n d / 2 + tau d H 2 / 4) ∧
      Real.log (G d H) - (v m n d / 2 + tau d H 2 / 4) ≤ C * tau d H 3 := by
  have r0 : 0 < max ρ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have r1 : max ρ (1 / 2) < 1 := max_lt hρ (by norm_num)
  refine ⟨1 / (1 - max ρ (1 / 2) ^ 2), by have : 0 < 1 - max ρ (1 / 2) ^ 2 := by nlinarith
                                          positivity, fun m n d e hm hmn hd H hH hT => ?_⟩
  have g := _root_.DiagonalLog.logG r0 r1 hmn (hm.trans hmn) hd H hH (hT.trans (le_max_left _ _))
  exact ⟨g.2.1, g.2.2.1⟩

end FiniteMath.Verification.DiagonalLog
