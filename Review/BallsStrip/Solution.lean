module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.BallsStripProof.Answer

@[expose] public section

/-! # A few lines of a random table with fixed line sums

Companion to Paper 8, Rank distance in regular binary matrices, the lemma on a few lines of the
Section on scores. A table has n rows, n columns and exactly d ones on every line, with
eta n ≤ d ≤ (1 - eta) n, and is chosen uniformly. Fix a set I of rows and a set J of columns and
condition on their common corner. The rest of these lines is then close to independent segments,
each uniform with the weight left by the corner. -/

noncomputable section
namespace FiniteMath.Verification.BallsStrip
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

/-- Outcomes on the lines outside the corner: the segments of the rows I outside the columns J,
and the segments of the columns J outside the rows I. -/
abbrev Segments {n : ℕ} (I J : Finset (Fin n)) :=
  (I → {j // j ∉ J} → Bool) × ({i // i ∉ I} → J → Bool)

/-- The common corner of the rows I and the columns J. -/
def corner {n : ℕ} (I J : Finset (Fin n)) (X : Table n) : I → J → Bool := fun i j => X i j

def segments {n : ℕ} (I J : Finset (Fin n)) (X : Table n) : Segments I J :=
  (fun i j => X i j, fun i j => X i j)

/-- The segments that give every line in I and J the weight d together with the corner z. Each
segment has a prescribed weight and there is no other condition. -/
def fillings {n : ℕ} (d : ℕ) {I J : Finset (Fin n)} (z : I → J → Bool) : Finset (Segments I J) :=
  univ.filter fun s => (∀ i, #{j | z i j = true} + #{j | s.1 i j = true} = d) ∧
    ∀ j, #{i | z i j = true} + #{i | s.2 i j = true} = d

/-- The probability Q(A) when all segments are independent, each uniform with its weight. -/
def independent {n : ℕ} (d : ℕ) {I J : Finset (Fin n)} (z : I → J → Bool) (A : Segments I J → Prop) : ℝ :=
  (#{s ∈ fillings d z | A s} : ℝ) / #(fillings d z)

/-- The probability of A for a uniform table, given that the corner is z. -/
def conditional {n : ℕ} (d : ℕ) {I J : Finset (Fin n)} (z : I → J → Bool) (A : Segments I J → Prop) : ℝ :=
  (#{X ∈ tables n d | corner I J X = z ∧ A (segments I J X)} : ℝ) / #{X ∈ tables n d | corner I J X = z}

/-- Boundedly many rows and columns: pr(A | corner) = (1 + o(1)) Q(A) + O_D(n^(-D)), uniformly in
the degree, the lines, the feasible corner z and the event A. -/
theorem strip_relative {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ D : ℕ, ∃ K : ℝ, ∀ n d : ℕ, 1 ≤ n →
      η * n ≤ d → d ≤ (1 - η) * n → ∀ I J : Finset (Fin n), #I ≤ m → #J ≤ m →
        ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ A : Segments I J → Prop,
          |conditional d z A - independent d z A| ≤ ε n * independent d z A + K / n ^ D := BallsStrip.relative hη m

/-- Boundedly many rows and columns: the two probabilities agree up to a constant factor. -/
theorem strip_bounded {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n →
      η * n ≤ d → d ≤ (1 - η) * n → ∀ I J : Finset (Fin n), #I ≤ m → #J ≤ m →
        ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ A : Segments I J → Prop,
          C⁻¹ * independent d z A ≤ conditional d z A ∧ conditional d z A ≤ C * independent d z A := BallsStrip.bounded hη m

/-- A growing number m ≤ κ n of lines: the factor is exp(O(m^2)). The paper takes only rows (J
empty) or only columns (I empty). Here both sets may be present. -/
theorem strip_many {η : ℝ} (hη : 0 < η) :
    ∃ C κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n d m : ℕ, n₀ ≤ n →
      η * n ≤ d → d ≤ (1 - η) * n → m ≤ κ * n → ∀ I J : Finset (Fin n), #I ≤ m → #J ≤ m →
        ∀ z : I → J → Bool, (∃ X ∈ tables n d, corner I J X = z) → ∀ A : Segments I J → Prop,
          Real.exp (-(C * m ^ 2)) * independent d z A ≤ conditional d z A ∧
            conditional d z A ≤ Real.exp (C * m ^ 2) * independent d z A := BallsStrip.many hη

end FiniteMath.Verification.BallsStrip
