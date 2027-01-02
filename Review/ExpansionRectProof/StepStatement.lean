module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Steps inside three proofs about relations and rank deficiency

Matrices are real and have m rows and n columns. The first part reads off
the list retained at the cutoff 2^(−k). The second bounds how much the
expected number of relation spaces overcounts for fair signs. The third
does the same for the law with rare zeros and biased signs at deficiency
two. The last part counts surjections.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSteps

open Filter Finset Module Topology
open scoped Classical Matrix

/-- A space of allowed columns. For relations among the columns the same
convention applies to the transpose. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m n : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

/-- The sign vectors in V. -/
def accepted (V : Space m) : Finset (Fin m → Bool) := univ.filter fun y => signs y ∈ V

/-- The mass of V under independent fair signs. -/
def fairMass (V : Space m) : ℝ := ((accepted V).card : ℝ) / 2^m

/-- Codimension exactly k and as many sign vectors as possible. -/
def Maximal (k : ℕ) (V : Space m) : Prop := finrank ℝ V + k = m ∧ (accepted V).card = 2^(m-k)

/-! ## The list at the cutoff 2^(−k) -/

/-- The grid is {−1,0,1} when D is true and {−1,1} when D is false. The
space is spanned by its grid points, has codimension at least d and has
fair mass at least B. -/
def Admissible (D : Bool) (B : ℝ) (d : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + d ≤ m ∧ B ≤ fairMass V

/-- The recursion for the weights, starting with the largest spaces. -/
def WeightedList (D : Bool) (B : ℝ) (d : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B d V) ∧ ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

/-! ## Fair signs -/

/-- Every column of A lies in V. -/
def Occurs (V : Space m) (A : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ j, (fun i => A i j) ∈ V

/-- The number of members of F that occur among the rows of A plus the
number of members of G that occur among its columns. -/
def count (F : Finset (Space m)) (G : Finset (Space n)) (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (F.filter fun V => Occurs V A).card + (G.filter fun U => Occurs U Aᵀ).card

def signMatrix (x : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if x i j then 1 else -1

def fairProbability (m n : ℕ) (E : Matrix (Fin m) (Fin n) ℝ → Prop) : ℝ :=
  ((univ.filter fun x : Fin m → Fin n → Bool => E (signMatrix x)).card : ℝ) / 2^(m*n)

/-- The expected count for independent fair signs. -/
def expectation (F : Finset (Space m)) (G : Finset (Space n)) : ℝ :=
  (∑ x : Fin m → Fin n → Bool, (count F G (signMatrix x) : ℝ)) / 2^(m*n)

/-- The full list of possibilities. The column side is used only for squares. -/
def Lists (k : ℕ) (R : Finset (Space m)) (C : Finset (Space n)) : Prop :=
  (∀ V, V ∈ R ↔ Maximal k V) ∧ ∀ U, U ∈ C ↔ m = n ∧ Maximal k U

/-- The deficiency is exactly k when point is true, and at least k otherwise. -/
def Deficient (point : Bool) (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  if point then A.rank + k = m else A.rank + k ≤ m

/-- Exact deficiency, one occurrence on the full list, and that one selected. -/
def Unique (k : ℕ) (R F : Finset (Space m)) (C G : Finset (Space n))
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A.rank + k = m ∧ count R C A = 1 ∧ count F G A = 1

/-- The loss Δ, the expected full count minus the probability that the
deficiency is exactly k and some listed space occurs. -/
def loss (k : ℕ) (R : Finset (Space m)) (C : Finset (Space n)) : ℝ :=
  expectation R C - fairProbability m n (fun A => A.rank + k = m ∧ 0 < count R C A)

/-! ## Rare zeros and biased signs -/

/-- The masses of the letters 0, +1 and −1, in this order. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- Independent entries. The sample lists the columns. -/
def probability (m n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin m) (Fin n) ℝ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    if E (Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)) then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- The mass of V under the actual product law. -/
def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3,
    if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then ∏ i, entry ρ δ (y i) else 0

/-- The largest entry mass. -/
def largest (ρ δ : ℝ) : ℝ := max ρ (max ((1-ρ)*(1/2+δ)) ((1-ρ)*(1/2-δ)))

/-! ## Surjections -/

end FiniteMath.Verification.ExpansionLinkSteps
end
