module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.DiagonalLogProof.Signed

@[expose] public section

/-! # The effect of a prescribed diagonal through the fourth moment

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Theorem 2.1. A regular table is a binary m x n matrix with
d = δn ones in every row and e = δm ones in every column, chosen uniformly, with 1 ≤ m ≤ n and η ≤ δ ≤ 1 - η. F is an event of
probability e^(-L) > 0 that is invariant under column permutations and Z prescribes a one in m fixed positions, one per row in
distinct columns. The Hanson-Wright inequality, a cited theorem, is an explicit hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalResponse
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

/-- The conditional expectation of X given E. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- F is invariant under column permutations. -/
def Invariant {m n : ℕ} (F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  ∀ (τ : Equiv.Perm (Fin n)) (H : Fin m → Fin n → Bool), F H → F fun i j => H i (τ j)

/-- M(F) = pr(F | Z) / pr(F). -/
def M {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- T = (H - δJ) / (δn). -/
def T {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  (density n d * n)⁻¹ • Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- τ_{2j} = tr (T T^t)^j. -/
def tau {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (j : ℕ) : ℝ := ((T d H * (T d H)ᵀ) ^ j).trace

/-- Δ = τ_4 - v^2 / (m - 1). -/
def Δ {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := tau d H 2 - v m n d ^ 2 / (m - 1)

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- Theorem 2.1, display (signed): M(F) = 1 + (E[Δ | F] - v^2/n) / 4 + O(m/n^3 + L^3/n^6) for L ≤ κ n^2, where κ and the constant
depend only on η. This contains the uniform statement for L = o(n^2). -/
theorem signed (hw : HansonWrightStatement) (η : ℝ) (hη : 0 < η) : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop), Invariant F →
    ∀ L : ℝ, pr m n d e F = Real.exp (-L) → L ≤ κ * n ^ 2 →
      |M d e π F - (1 + 1 / 4 * (mean m n d e F (Δ d) - v m n d ^ 2 / n))| ≤ C * (m / n ^ 3 + L ^ 3 / n ^ 6) := by
  obtain ⟨κ, C, κ0, -, C0, h⟩ := _root_.DiagonalLog.signed hη hw
  refine ⟨κ, C, κ0, C0, fun m n d e hm hmn h1 h2 π F hF L hL hLn => ?_⟩
  have hd := _root_.DiagonalLog.pos_d hη h1
  have eM : M d e π F = DiagonalIdentities.mean m n d e F (DiagonalIdentities.R d) /
      DiagonalIdentities.mean m n d e (fun _ => True) (DiagonalIdentities.R d) := DiagonalIdentities.permute (hm.trans hmn) hd π F hF
  rw [eM]
  exact h m n d e hm hmn h1 h2 F L hL hLn

/-- Theorem 2.1, display (unrestricted): log(pr(Z)/δ^m) = v/2 + (a-1)v/(6n) + a v/(4n(m-1)) + O(m/n^3). There is at least one
regular table, so that the probability makes sense. -/
theorem unrestricted (hw : HansonWrightStatement) (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → (∃ H : Fin m → Fin n → Bool, Regular d e H) → ∀ π : Fin m ↪ Fin n,
      0 < pr m n d e (Prescribed π) ∧
      |Real.log (pr m n d e (Prescribed π) / density n d ^ m) -
        (v m n d / 2 + (a n d - 1) * v m n d / (6 * n) + a n d * v m n d / (4 * n * (m - 1)))| ≤ C * (m / n ^ 3) := by
  obtain ⟨C, c, C0, c0, h⟩ := _root_.DiagonalLog.base hη hw
  refine ⟨C, C0, fun m n d e hm hmn h1 h2 hex π => ?_⟩
  have hn := hm.trans hmn
  have hd := _root_.DiagonalLog.pos_d hη h1
  obtain ⟨b1, -, -, -, -, b6⟩ := h m n d e hm hmn h1 h2 hex
  have eZ : pr m n d e (Prescribed π) / density n d ^ m = DiagonalIdentities.mean m n d e (fun _ => True) (DiagonalIdentities.R d) :=
    _root_.DiagonalLog.prob_Z hn hd π
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : 0 < density n d := by have : η ≤ density n d := h1
                                  linarith
  have r0 := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (lt_of_lt_of_le c0 b1)
  rw [← eZ] at r0 b6
  refine ⟨by rwa [div_pos_iff_of_pos_right (by positivity)] at r0, ?_⟩
  obtain ⟨H, hH⟩ := hex
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast _root_.DiagonalLog.two_rows hη hm hn h1 h2 H hH
  have m1 : (m : ℝ) - 1 ≠ 0 := by intro hc; linarith
  have e1 : v m n d / 2 + (a n d - 1) * v m n d / (6 * n) + a n d * v m n d / (4 * n * (m - 1)) =
      v m n d / 2 - v m n d * (2 + a n d + 3 * v m n d) / (12 * n) + (v m n d ^ 2 / (m - 1) + v m n d ^ 2 / n) / 4 := by
    unfold v; field_simp; ring
  rw [e1]; exact b6

end FiniteMath.Verification.DiagonalResponse
