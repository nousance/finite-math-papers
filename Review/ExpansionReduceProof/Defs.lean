module

public import Review.ExpansionTermsProof.ReductionDefs

@[expose] public section

/-! # The definitions of the statement files `ExpansionReduceSteps` and `ExpansionReduceSquare` -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical ENNReal

variable {m n d N : ℕ}

/-- The mean of an entry. -/
def mean (ρ δ : ℝ) : ℝ := ∑ a, entry ρ δ a * letter a

/-- The operator norm of `A` is at most `K`. -/
def NormLe (A : Matrix (Fin m) (Fin n) ℝ) (K : ℝ) : Prop := ∀ v, norm₂ (A *ᵥ v) ≤ K * norm₂ v

/-- The Frobenius norm of the rows of `A` in `S`. -/
def normF (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := √(∑ i ∈ S, ∑ j, A i j ^ 2)

/-- The entropy `H(u)` with natural logarithms. -/
def entropy (u : ℝ) : ℝ := -u * Real.log u - (1 - u) * Real.log (1 - u)

/-- The probability that `⟨v, Y⟩ = z` for a random row `Y`. -/
def rowAtom (ρ δ : ℝ) (v : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ y : Fin n → Fin 3, if ∑ i, v i * letter (y i) = z then ∏ i, entry ρ δ (y i) else 0

/-- Every column of `A` satisfies the relations in `H`: the space `H` is a left witness. -/
def Witness (H : Relations m) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j, Satisfies H fun i => A i j

/-- Some listed space of dimension `d` is a left witness. -/
def HasListed (θ : ℝ) (d : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ H ∈ listed θ m d, Witness H A

/-- The rank of the head `M_S`, the rows of `A` in `S`. -/
def headRank (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (A.submatrix (fun i : S => (i : Fin m)) id).rank

/-- The event `E` is visible from the rows in `S`. -/
def Visible (S : Finset (Fin m)) (E : Set (Draw m n)) : Prop :=
  ∀ x y : Draw m n, (∀ i ∈ S, x i = y i) → (x ∈ E ↔ y ∈ E)

end FiniteMath.Verification.ExpansionReduceSteps

namespace FiniteMath.Verification.ExpansionReduceSquare

open Finset Filter Module Topology Matrix ExpansionTermsReduction ExpansionReduceSteps
open scoped Classical ENNReal

variable {m n d : ℕ}

/-- A relation between the rows of `A` in `S`. -/
def Relation (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) : Prop :=
  c ᵥ* A = 0 ∧ ∀ i ∉ S, c i = 0

/-- A nonzero relation between at most `8 (d - 1)` rows. -/
def Short (d : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ S : Finset (Fin m), S.card ≤ 8 * (d - 1) ∧ ∃ c, c ≠ 0 ∧ Relation S A c

/-- The rank event for a square matrix, without a listed witness on either side. -/
def Residual (θ : ℝ) (d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.rank + d ≤ n ∧ ¬ HasListed θ d A ∧ ¬ HasListed θ d Aᵀ

end FiniteMath.Verification.ExpansionReduceSquare
end
