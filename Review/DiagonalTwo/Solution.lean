module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Review.DiagonalLogProof.Two

@[expose] public section

/-! # The multiplier of rank two at half density

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 4.1, the display (two). A regular table is a
binary m x n matrix with d ones in every row and e ones in every column, chosen uniformly. Here m = n = 2k and d = e = k. Z
prescribes a one in n fixed positions, one per row in distinct columns. The Hanson-Wright inequality, a cited theorem, is an
explicit hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalTwo
open Finset Matrix Filter Topology
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The rank over the reals. -/
def rank {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ := (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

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

/-- M(rk H = 2) ~ (π n / (2e))^(1/2) in a square of even order n = 2k at half density. The event is not empty. -/
theorem rank_two (hw : HansonWrightStatement) (π : ∀ k : ℕ, Fin (2 * k) ↪ Fin (2 * k)) :
    (∀ k : ℕ, 1 ≤ k → 0 < pr (2 * k) (2 * k) k k fun H => rank H = 2) ∧
    Tendsto (fun k : ℕ => M k k (π k) (fun H => rank H = 2) / Real.sqrt (Real.pi * (2 * k : ℕ) / (2 * Real.exp 1))) atTop (𝓝 1) := by
  constructor
  · intro k hk
    obtain ⟨H, hr, h2⟩ := _root_.DiagonalLog.blocks_two hk
    refine div_pos ?_ ?_
    · exact Nat.cast_pos.mpr (card_pos.mpr ⟨H, _root_.DiagonalLog.mem_fam.mpr ⟨hr, h2⟩⟩)
    · exact Nat.cast_pos.mpr (card_pos.mpr ⟨H, by rw [mem_filter]; exact ⟨mem_univ _, hr⟩⟩)
  · refine (_root_.DiagonalLog.lim_two (η := 1 / 2) (by norm_num) le_rfl hw).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have e1 : M k k (π k) (fun H => rank H = 2) = _ := DiagonalIdentities.permute (by omega) hk (π k) (fun H => rank H = 2)
      fun τ H hH => (_root_.DiagonalLog.rank_perm H τ).trans hH
    rw [e1]; rfl

end FiniteMath.Verification.DiagonalTwo
