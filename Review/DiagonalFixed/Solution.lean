module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.DiagonalFixedProof.Answer
public import Review.DiagonalGivenRows.Solution

@[expose] public section

/-! # The correction for a fixed loss of rank

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Theorem 1.3. A regular table is a binary m x n matrix with
d = δn ones in every row and e = δm ones in every column, chosen uniformly, with λn ≤ m ≤ n and η ≤ δ ≤ 1 - η. Z prescribes a one
in m fixed positions, one per row in distinct columns, and M(F) = pr(F | Z) / pr(F). For fixed k the rank events D = k and D ≥ k
have M(F) = 1 + k a^2 / (2 n^2) + o(n^(-2)) with a = (1 - δ) / δ. In a square with k = 1 the event is intersected with F_1 (some
minor of order n - 2 of H - δJ vanishes) or with S_tau (the row or column space of H - δJ contains a sparse vector). The error
o(n^(-2)), uniform in m, δ and the positions, is written with ε and a cutoff for n that depends on λ, η, k, ε (and τ) only.

Two cited theorems are explicit hypotheses: the Hanson-Wright inequality for fair signs and the theorem of Canfield, Greenhill
and McKay on the number of dense binary tables with given line sums (`DenseEnumeration`). -/

noncomputable section
namespace FiniteMath.Verification.DiagonalFixed
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- a = (1 - δ) / δ. -/
def a (n d : ℕ) : ℝ := (1 - density n d) / density n d

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- M(F) = pr(F | Z) / pr(F). -/
def M {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- The rank deficiency D = m - rk H, with the rank over the reals. -/
def deficiency {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank

/-- The event F_1 for a square: some minor of order n - 2 of H - δJ vanishes. -/
def MinorVanishes {n : ℕ} (δ : ℝ) (H : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin (n - 2) ↪ Fin n, (Matrix.of fun i j => (if H (r i) (c j) then (1 : ℝ) else 0) - δ).det = 0

/-- The event S_tau for a square: the row space or the column space of H - δJ contains a nonzero vector with entries -1, 0, 1
and at most tau n nonzero entries. -/
def Sparse {n : ℕ} (τ δ : ℝ) (H : Fin n → Fin n → Bool) : Prop :=
  ∃ w : Fin n → ℝ, w ≠ 0 ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ (#{i | w i ≠ 0} : ℝ) ≤ τ * n ∧
    (w ∈ Submodule.span ℝ (Set.range fun i j => (if H i j then (1 : ℝ) else 0) - δ) ∨
      w ∈ Submodule.span ℝ (Set.range fun j i => (if H i j then (1 : ℝ) else 0) - δ))

/-- F has positive probability and M(F) = 1 + k a^2 / (2 n^2) up to ε / n^2. -/
def Corrected (ε : ℝ) (m n d e k : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : Prop :=
  0 < pr m n d e F ∧ |M d e π F - (1 + k * a n d ^ 2 / (2 * n ^ 2))| ≤ ε / n ^ 2

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- The number of binary m by n tables with row sums r and column sums t. -/
def tables {m n : ℕ} (r : Fin m → ℕ) (t : Fin n → ℕ) : ℕ :=
  #{X : Fin m → Fin n → Bool |
    (∀ i, #{j | X i j = true} = r i) ∧ ∀ j, #{i | X i j = true} = t j}

/-- The number of tables predicted by Canfield, Greenhill and McKay for row sums r and column
sums t of common total S. With q = S / (mn) the correction factor is
exp(-(1 - R / (q(1-q)mn)) (1 - C / (q(1-q)mn)) / 2), where R and C are the sums of the squared
deviations of the row sums and of the column sums from their means. -/
def predicted {m n : ℕ} (q : ℝ) (r : Fin m → ℕ) (t : Fin n → ℕ) : ℝ :=
  ((m * n).choose (∑ i, r i) : ℝ)⁻¹ * (∏ i, (n.choose (r i) : ℝ)) * (∏ j, (m.choose (t j) : ℝ)) *
    Real.exp (-(1 / 2) * (1 - (∑ i, ((r i : ℝ) - q * n) ^ 2) / (q * (1 - q) * m * n)) *
      (1 - (∑ j, ((t j : ℝ) - q * m) ^ 2) / (q * (1 - q) * m * n)))

/-- Canfield, Greenhill and McKay, Theorem 1, for comparable dimensions and a density between
η and 1 - η. The row sums deviate from their mean by O(n^(1/2+θ)) and the column sums by
O(m^(1/2+θ)) for some small θ > 0. Then the number of tables is (1 + o(1)) times the
predicted number, uniformly. -/
def DenseEnumeration : Prop :=
  ∀ lam η : ℝ, 0 < lam → 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ K δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → lam * m ≤ n → ∀ q, η ≤ q → q ≤ 1 - η →
      ∀ (r : Fin m → ℕ) (t : Fin n → ℕ), (∑ i, r i : ℝ) = q * m * n → ∑ j, t j = ∑ i, r i →
        (∀ i, |(r i : ℝ) - q * n| ≤ K * (n : ℝ) ^ (1 / 2 + θ)) →
        (∀ j, |(t j : ℝ) - q * m| ≤ K * (m : ℝ) ^ (1 / 2 + θ)) →
          |(tables r t : ℝ) / predicted q r t - 1| ≤ δ

/-- Lemma 6.1. -/
theorem given (hw : HansonWrightStatement) (cgm : DenseEnumeration) : _root_.DiagonalFixed.GivenRows := by
  intro h lam η ε hl hη hε
  obtain ⟨n₀, H⟩ := FiniteMath.Verification.DiagonalGivenRows.prescribed cgm h hl hη hε
  exact ⟨n₀, fun m n h1 h2 h3 d e h4 h5 h6 ρ u hu => (H m n h1 h2 h3 d e h4 h5 h6 ρ u hu).2.2.2⟩

/-- Theorem 1.3 for m < n. -/
theorem rectangle (hw : HansonWrightStatement) (cgm : DenseEnumeration) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m < n → ∀ d e : ℕ, m * d = n * e → η ≤ density n d → density n d ≤ 1 - η →
      ∀ π : Fin m ↪ Fin n, Corrected ε m n d e k π (fun H => deficiency H = k) ∧ Corrected ε m n d e k π (fun H => k ≤ deficiency H) := by
  obtain ⟨n₀, h⟩ := _root_.DiagonalFixed.rectangle_ratio hw cgm (given hw cgm) hl hη hε hk
  refine ⟨n₀, fun m n h1 h2 h3 d e h4 h5 h6 π => ⟨?_, ?_⟩⟩
  · exact h m n h1 h2 h3 d e h4 h5 h6 π (fun H => deficiency H = k) (Or.inl (by simp; rfl))
  · exact h m n h1 h2 h3 d e h4 h5 h6 π (fun H => k ≤ deficiency H) (Or.inr (by simp; rfl))

/-- Theorem 1.3 for m = n and k ≥ 2. -/
theorem square (hw : HansonWrightStatement) (cgm : DenseEnumeration) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, η ≤ density n d → density n d ≤ 1 - η →
      ∀ π : Fin n ↪ Fin n, Corrected ε n n d d k π (fun H => deficiency H = k) ∧ Corrected ε n n d d k π (fun H => k ≤ deficiency H) := by
  obtain ⟨n₀, h⟩ := _root_.DiagonalFixed.many_ratio hw cgm (given hw cgm) hη hε hk
  refine ⟨n₀, fun n h1 d h5 h6 π => ⟨?_, ?_⟩⟩
  · exact h n h1 d h5 h6 π (fun H => deficiency H = k) (Or.inl (by simp; rfl))
  · exact h n h1 d h5 h6 π (fun H => k ≤ deficiency H) (Or.inr (by simp; rfl))

/-- Theorem 1.3 for m = n and k = 1, with a vanishing minor of order n - 2. -/
theorem square_minor (hw : HansonWrightStatement) (cgm : DenseEnumeration) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, η ≤ density n d → density n d ≤ 1 - η →
      ∀ π : Fin n ↪ Fin n, Corrected ε n n d d 1 π (fun H => deficiency H = 1 ∧ MinorVanishes (density n d) H) ∧
        Corrected ε n n d d 1 π (fun H => 1 ≤ deficiency H ∧ MinorVanishes (density n d) H) := by
  obtain ⟨n₀, h⟩ := _root_.DiagonalFixed.minor_ratio hw cgm (given hw cgm) hη hε
  exact ⟨n₀, fun n h1 d h5 h6 π => ⟨h n h1 d h5 h6 π _ (Or.inl rfl), h n h1 d h5 h6 π _ (Or.inr rfl)⟩⟩

/-- Theorem 1.3 for m = n and k = 1, with a sparse vector in the row or column space. The conditions on tau are those of
Theorem 14.1 of Paper 8. -/
theorem square_sparse (hw : HansonWrightStatement) (cgm : DenseEnumeration) {η τ ε : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hτ1 : τ < η * (1 - η)) (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, η ≤ density n d → density n d ≤ 1 - η →
      ∀ π : Fin n ↪ Fin n, Corrected ε n n d d 1 π (fun H => deficiency H = 1 ∧ Sparse τ (density n d) H) ∧
        Corrected ε n n d d 1 π (fun H => 1 ≤ deficiency H ∧ Sparse τ (density n d) H) := by
  obtain ⟨n₀, h⟩ := _root_.DiagonalFixed.sparse_ratio hw cgm (given hw cgm) hη hτ hτ1 hτ2 hε
  exact ⟨n₀, fun n h1 d h5 h6 π => ⟨h n h1 d h5 h6 π _ (Or.inl rfl), h n h1 d h5 h6 π _ (Or.inr rfl)⟩⟩

end FiniteMath.Verification.DiagonalFixed

#print axioms FiniteMath.Verification.DiagonalFixed.rectangle
#print axioms FiniteMath.Verification.DiagonalFixed.square
#print axioms FiniteMath.Verification.DiagonalFixed.square_minor
#print axioms FiniteMath.Verification.DiagonalFixed.square_sparse
