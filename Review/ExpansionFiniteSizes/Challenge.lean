module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

/-!
# Lower bounds at every size

The inequalities of "Checks at a fixed size" in The second term in the singularity probability of
a random sign matrix, and the expected numbers used there as references. The entries are
independent with values 0, +1 and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ). Fair signs are
ρ = δ = 0. There is no condition on the size.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionFiniteSizes

open Finset
open scoped Classical

variable {n r : ℕ}

/-! ## Counts -/

/-- A signed set of k rows up to simultaneous reversal. The set of rows is p.1 and p.2 is the
set of those with a minus sign. The first row has a plus sign. -/
def Pattern (k : ℕ) (p : Finset (Fin r) × Finset (Fin r)) : Prop :=
  p.1.card = k ∧ p.2 ⊆ p.1 ∧ ∀ i ∈ p.2, ∃ j ∈ p.1, j < i

/-- The signed sum of the rows. -/
def signedSum (A : Fin r → Fin n → ℤ) (p : Finset (Fin r) × Finset (Fin r)) (j : Fin n) : ℤ :=
  ∑ i ∈ p.1, (if i ∈ p.2 then -1 else 1) * A i j

/-- The number of signed sets of k rows with sum zero. -/
def relations (k : ℕ) (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun p => Pattern k p ∧ ∀ j, signedSum A p j = 0).card

/-- The number N_k of prescriptions on either side of a square. -/
def prescriptions (k : ℕ) (A : Fin n → Fin n → ℤ) : ℕ :=
  relations k A + relations k fun i j => A j i

/-- The number of successful signed triples. -/
def triples (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun p => Pattern 3 p ∧ ∀ j, signedSum A p j = 1 ∨ signedSum A p j = -1).card

/-- The number of successful triples with a row that the sum copies up to sign. -/
def copies (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun q : (Finset (Fin r) × Finset (Fin r)) × Fin r =>
    (Pattern 3 q.1 ∧ ∀ j, signedSum A q.1 j = 1 ∨ signedSum A q.1 j = -1) ∧
      (signedSum A q.1 = A q.2 ∨ signedSum A q.1 = -A q.2)).card

/-- The rank over the real numbers. -/
def realRank (A : Fin n → Fin n → ℤ) : ℕ :=
  (Matrix.of fun i j => (A i j : ℝ) : Matrix (Fin n) (Fin n) ℝ).rank

/-- An extra vertex: a sign vector in the real span of the rows that differs from every row and
its negative. -/
def Extra (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  (∀ j, v j = 1 ∨ v j = -1) ∧
    (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ∧
    ∀ i, v ≠ A i ∧ v ≠ -A i

/-! ## Independent entries -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The probability of an event for r independent rows of length n. -/
def probability (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, if E (fun i j => letter (X i j)) then
    ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The mean of a function of r independent rows of length n. -/
def mean (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℝ) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, f (fun i j => letter (X i j)) * ∏ i, ∏ j, entry ρ δ (X i j)

/-- The probability that a signed sum of k independent copies, j of them with a minus sign,
vanishes. This is p_j for k = 2 and w_j for k = 4. -/
def vanish (ρ δ : ℝ) (k j : ℕ) : ℝ :=
  ∑ x : Fin k → Fin 3, if ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0 then
    ∏ i, entry ρ δ (x i) else 0

/-- The probability t_j that a signed sum of three independent copies, j of them with a minus
sign, is 1 or −1. -/
def success (ρ δ : ℝ) (j : ℕ) : ℝ :=
  ∑ x : Fin 3 → Fin 3, if |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1 then
    ∏ i, entry ρ δ (x i) else 0

/-! ## Expected numbers -/

theorem mean_pairs {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => prescriptions 2 A) =
      2 * n.choose 2 * (vanish ρ δ 2 0 ^ n + vanish ρ δ 2 1 ^ n) := by
  sorry

theorem mean_fours {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => prescriptions 4 A) =
      2 * n.choose 4 * (vanish ρ δ 4 0 ^ n + 4 * vanish ρ δ 4 1 ^ n + 3 * vanish ρ δ 4 2 ^ n) := by
  sorry

/-- The expected number T_r of successful triples. -/
theorem mean_triples {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (r n : ℕ) :
    mean r n ρ δ (fun A => triples A) =
      r.choose 3 * (success ρ δ 0 ^ n + 3 * success ρ δ 1 ^ n) := by
  sorry

/-! ## Lower bounds -/

/-- Singularity without a pair of equal or opposite rows or columns. -/
theorem singular_lower {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => (prescriptions 4 A : ℝ) - (prescriptions 4 A).choose 2 -
        prescriptions 4 A * prescriptions 2 A) ≤
      probability n n ρ δ (fun A => realRank A < n ∧ prescriptions 2 A = 0) := by
  sorry

/-- The same without zero rows and zero columns. -/
theorem singular_lower_nonzero {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => (prescriptions 4 A : ℝ) - (prescriptions 4 A).choose 2 -
        prescriptions 4 A * prescriptions 2 A) - 2 * n * ρ^n ≤
      probability n n ρ δ (fun A => realRank A < n ∧ prescriptions 2 A = 0 ∧
        (∀ i, ∃ j, A i j ≠ 0) ∧ ∀ j, ∃ i, A i j ≠ 0) := by
  sorry

/-- An extra vertex in the span of r rows. -/
theorem span_lower {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (r n : ℕ) :
    mean r n ρ δ (fun A => (triples A : ℝ) - (triples A).choose 2 - copies A) ≤
      probability r n ρ δ (fun A => ∃ v, Extra A v) := by
  sorry

end FiniteMath.Verification.ExpansionFiniteSizes
end
