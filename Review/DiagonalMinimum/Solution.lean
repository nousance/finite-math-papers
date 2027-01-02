module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.DiagonalLogProof.Floor

@[expose] public section

/-! # Nearly equal intersections and small rank

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Proposition 4.2 and Corollary 4.3. The last sentence of
the proposition is display (floor) of Theorem 1.1, see DiagonalMain. A regular table is a binary m x n matrix with d = δn ones
in every row and e = δm ones in every column, chosen uniformly, with 1 ≤ m ≤ n and η ≤ δ ≤ 1 - η. F is an event of probability
e^(-L) > 0 that is invariant under column permutations and Z prescribes a one in m fixed positions, one per row in distinct
columns. The Hanson-Wright inequality, a cited theorem, is an explicit hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalMinimum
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

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- R(H) = inj(H) / ((n)_m δ^m). -/
def R {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := inj H / (n.descFactorial m * density n d ^ m)

/-- The rank over the reals. -/
def rank {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ := (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank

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

/-- Proposition 4.2, display (lbdet), for every regular table: log(R(H) / E R(H)) ≥ -v^2/(4n) + (1/4 - C/n) Δ - C m/n^3 with C
depending only on η. Both R(H) and its mean over all tables are positive. -/
theorem lower_bound (hw : HansonWrightStatement) (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n →
    η ≤ density n d → density n d ≤ 1 - η → ∀ H : Fin m → Fin n → Bool, Regular d e H →
      0 < R d H ∧ 0 < mean m n d e (fun _ => True) (R d) ∧
      -(v m n d ^ 2 / (4 * n)) + (1 / 4 - C / n) * Δ d H - C * (m / n ^ 3) ≤ Real.log (R d H / mean m n d e (fun _ => True) (R d)) := by
  obtain ⟨C, C0, h⟩ := _root_.DiagonalLog.lbdet hη hw
  exact ⟨C, C0, fun m n d e hm hmn h1 h2 H hH => h m n d e hm hmn h1 h2 H hH⟩

/-- Corollary 4.3: 0 < ε < 1 and m/n ≥ l > 0. If F is nonempty and invariant and forces rk H - 1 ≤ (1-ε)(m-1)n/(m-1+n), then
M(F) ≥ 1 + c/n for n ≥ N, with c > 0 and N depending only on η, ε and l. -/
theorem small_rank (hw : HansonWrightStatement) (η ε l : ℝ) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < l) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (m n d e : ℕ), 1 ≤ m → m ≤ n → N ≤ n → l * n ≤ m →
    η ≤ density n d → density n d ≤ 1 - η → ∀ (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop), Invariant F →
    (∃ H, Regular d e H ∧ F H) →
    (∀ H, Regular d e H → F H → (rank H : ℝ) - 1 ≤ (1 - ε) * ((m - 1) * n / (m - 1 + n))) → 1 + c / n ≤ M d e π F := by
  obtain ⟨c, N, c0, h⟩ := _root_.DiagonalLog.small_rank hη hε hε1 hl hw
  refine ⟨c, N, c0, fun m n d e hm hmn hN hln h1 h2 π F hF hex hr => ?_⟩
  have hd := _root_.DiagonalLog.pos_d hη h1
  have eM : M d e π F = DiagonalIdentities.mean m n d e F (DiagonalIdentities.R d) /
      DiagonalIdentities.mean m n d e (fun _ => True) (DiagonalIdentities.R d) := DiagonalIdentities.permute (hm.trans hmn) hd π F hF
  rw [eM]
  exact h m n d e hm hmn hN hln h1 h2 F hex hr

end FiniteMath.Verification.DiagonalMinimum
