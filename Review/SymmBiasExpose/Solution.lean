module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Review.SymmBiasProof.Expose

@[expose] public section

/-! # Attaining the available rank

Paper 11, Lemma E in Section 8.1. All laws are finite: an entry is a function `val i j` of an
outcome in a finite type `κ`, with weights `w i j`. An outcome is drawn for every position,
only the positions on and above the diagonal are read. -/

noncomputable section
namespace FiniteMath.Verification.SymmBiasExpose
open Finset
open scoped Classical

variable {κ K : Type} [Fintype κ] [Field K]

/-- Independent outcomes, one for each position, with their laws. -/
structure IsLaw {n : ℕ} (w : Fin n → Fin n → κ → ℝ) : Prop where
  nonneg : ∀ i j x, 0 ≤ w i j x
  total : ∀ i j, ∑ x, w i j x = 1

/-- The probability of an event under the product law. -/
def prob {n : ℕ} (w : Fin n → Fin n → κ → ℝ) (S : (Fin n → Fin n → κ) → Prop) : ℝ :=
  ∑ ω ∈ univ.filter S, ∏ i, ∏ j, w i j (ω i j)

/-- The probability that an entry with values `v` takes the value `z`. -/
def atom (w : κ → ℝ) (v : κ → K) (z : K) : ℝ := ∑ x ∈ univ.filter fun x => v x = z, w x

/-- The symmetric matrix whose entries on and above the diagonal are read from the outcomes. -/
def symmetric {n : ℕ} (val : Fin n → Fin n → κ → K) (ω : Fin n → Fin n → κ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i ≤ j then val i j (ω i j) else val j i (ω j i)

/-- The same matrix with the fixed matrix `M` in the first `m` rows and columns. -/
def extend {m a : ℕ} (M : Matrix (Fin m) (Fin m) K) (val : Fin (m+a) → Fin (m+a) → κ → K)
    (ω : Fin (m+a) → Fin (m+a) → κ) : Matrix (Fin (m+a)) (Fin (m+a)) K :=
  Matrix.of fun i j => if h : (i:ℕ) < m ∧ (j:ℕ) < m then M ⟨i, h.1⟩ ⟨j, h.2⟩
    else symmetric val ω i j

/-- The law of independent bits, one with probability `p`. -/
def bits (n : ℕ) (p : ℝ) : Fin n → Fin n → Bool → ℝ := fun _ _ b => if b then p else 1 - p

/-- The symmetric 0/1 matrix with zero diagonal read from bits above the diagonal. -/
def hollow {n : ℕ} (ω : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i < j ∧ ω i j = true) ∨ (j < i ∧ ω j i = true) then 1 else 0

/-- Lemma E, first part. A fixed symmetric matrix `M` of order `m` and nullity `d` receives
`a ≤ d` new vertices. The new entries off the diagonal are independent with atoms at most `q`.
The new diagonal entries have any law of their own, a prescribed value being the case of a
constant `val i i`. The factor for `j` here is the factor for `j+1` in the paper. -/
theorem available_rank (m a d : ℕ) (M : Matrix (Fin m) (Fin m) K) (hM : ∀ i j, M i j = M j i)
    (hd : M.rank + d = m) (ha : a ≤ d) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1)
    (w : Fin (m+a) → Fin (m+a) → κ → ℝ) (hw : IsLaw w) (val : Fin (m+a) → Fin (m+a) → κ → K)
    (hq : ∀ i j : Fin (m+a), i < j → m ≤ (j:ℕ) → ∀ z, atom (w i j) (val i j) z ≤ q) :
    ∏ j ∈ range a, (1 - q^(d-j)) ≤
      prob w fun ω => (extend M val ω).rank = M.rank + 2*a := by
  exact FiniteMath.SymmBias.available_rank m a d M hM hd ha q q0 q1 w hw.1 hw.2 val hq

/-- Lemma E, second part, free diagonal: independent entries on and above the diagonal. -/
theorem free_nonsingular (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (κ K : Type) [Fintype κ] [Field K] (n : ℕ) (w : Fin n → Fin n → κ → ℝ)
      (_ : IsLaw w) (val : Fin n → Fin n → κ → K)
      (_ : ∀ i j, i ≤ j → ∀ z, atom (w i j) (val i j) z ≤ q),
      c ≤ prob w fun ω => (symmetric val ω).det ≠ 0 := by
  obtain ⟨c, hc, h⟩ := FiniteMath.SymmBias.free_nonsingular q q0 q1
  exact ⟨c, hc, fun κ K _ _ n w hw val hq => h κ K n w hw.1 hw.2 val hq⟩

/-- Lemma E, second part, hollow Bernoulli matrices `V` and their shifts `V - λ J`. The bound
is uniform in the order, in `λ > 1` and in the law with both atoms at most `q`. -/
theorem hollow_nonsingular (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 2 ≤ n → 0 ≤ p → p ≤ 1 → max p (1-p) ≤ q →
      c ≤ prob (bits n p) (fun ω => (hollow ω).det ≠ 0) ∧
      ∀ l : ℝ, 1 < l → c ≤ prob (bits n p) fun ω => (hollow ω - Matrix.of fun _ _ => l).det ≠ 0 := by
  exact FiniteMath.SymmBias.hollow_nonsingular q q0 q1

end FiniteMath.Verification.SymmBiasExpose
