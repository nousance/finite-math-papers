module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.DiagonalLogProof.Deficiency

@[expose] public section

/-! # The effect of a prescribed diagonal on the rank

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Corollary 1.2. A regular table is a binary m x n matrix
with d = δn ones in every row and e = δm ones in every column, chosen uniformly, with 1 ≤ m ≤ n and η ≤ δ ≤ 1 - η, and D = m -
rk H. Z prescribes a one in m fixed positions, one per row in distinct columns. The Hanson-Wright inequality, a cited theorem,
is an explicit hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalDeficiency
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The rank over the reals. -/
def rank {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ := (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank

/-- The rank deficiency D = m - rk H. -/
def deficiency {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ := m - rank H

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

/-- Corollary 1.2: for k ≥ 1 attained by a regular table, k ≤ κ n and m ≥ m₀, the events D = k and D ≥ k both have
M = 1 + O(m k^(1/2) / n^(5/2) + k^2 / n^2). Here κ, m₀ and the constant depend only on η, which contains the uniform statement
for k = o(n) and m → ∞. -/
theorem rank_loss (hw : HansonWrightStatement) (η : ℝ) (hη : 0 < η) : ∃ (κ C : ℝ) (m₀ : ℕ), 0 < κ ∧ 0 < C ∧
    ∀ (m n d e : ℕ), m₀ ≤ m → m ≤ n → η ≤ density n d → density n d ≤ 1 - η → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ κ * n →
    (∃ H : Fin m → Fin n → Bool, Regular d e H ∧ deficiency H = k) → ∀ π : Fin m ↪ Fin n,
      |M d e π (fun H => deficiency H = k) - 1| ≤ C * (m * Real.sqrt k / (n : ℝ) ^ (5 / 2 : ℝ) + k ^ 2 / n ^ 2) ∧
      |M d e π (fun H => k ≤ deficiency H) - 1| ≤ C * (m * Real.sqrt k / (n : ℝ) ^ (5 / 2 : ℝ) + k ^ 2 / n ^ 2) := by
  obtain ⟨κ, C, m₀, κ0, C0, m1, h⟩ := _root_.DiagonalLog.rank_loss hη hw
  refine ⟨κ, C, m₀, κ0, C0, fun m n d e hm hmn h1 h2 k hk hkn ⟨H, hH, hHk⟩ π => ?_⟩
  have hm1 := m1.trans hm
  have hd := _root_.DiagonalLog.pos_d hη h1
  have hc := _root_.DiagonalLog.double H hH
  have hk' : k ≤ m - MarginRate.minRank m n d e := by
    have : MarginRate.minRank m n d e ≤ rank H := Nat.sInf_le ⟨H, hH, rfl⟩
    unfold deficiency at hHk; omega
  have inv : ∀ (τ : Equiv.Perm (Fin n)) (H : Fin m → Fin n → Bool), deficiency (fun i j => H i (τ j)) = deficiency H := fun τ H =>
    congrArg (fun r => m - r) (_root_.DiagonalLog.rank_perm H τ)
  have go := fun E hE => h m n d e hm hmn h1 h2 hc k hk hk' hkn E hE
  constructor
  · have e1 : M d e π (fun H => deficiency H = k) = _ := DiagonalIdentities.permute (hm1.trans hmn) hd π (fun H => deficiency H = k)
      fun τ H hH => by beta_reduce at hH ⊢; rw [inv]; exact hH
    rw [e1]; exact go _ (Or.inl rfl)
  · have e1 : M d e π (fun H => k ≤ deficiency H) = _ := DiagonalIdentities.permute (hm1.trans hmn) hd π (fun H => k ≤ deficiency H)
      fun τ H hH => by beta_reduce at hH ⊢; rw [inv]; exact hH
    rw [e1]; exact go _ (Or.inr rfl)

/-- Corollary 1.2, last sentence, for the adjacency matrix X of a uniform digraph on n vertices with all degrees d, δ = d/n: the
probability that X is singular when loops are forbidden, divided by the same probability when they are allowed, is
1 + O(n^(-3/2)). -/
theorem loops (hw : HansonWrightStatement) (η : ℝ) (hη : 0 < η) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (n d : ℕ), n₀ ≤ n → 1 ≤ n →
    η ≤ density n d → density n d ≤ 1 - η →
      0 < pr n n d d (fun X => rank X < n) ∧
      |pr n n d d (fun X => rank X < n ∧ ∀ i, X i i = false) / pr n n d d (fun X => ∀ i, X i i = false) /
        pr n n d d (fun X => rank X < n) - 1| ≤ C * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, n₀, C0, h⟩ := _root_.DiagonalLog.loops hη hw
  exact ⟨C, n₀, C0, fun n d hn hn1 h1 h2 => h n d hn hn1 h1 h2⟩

end FiniteMath.Verification.DiagonalDeficiency
