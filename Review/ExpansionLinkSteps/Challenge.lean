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

/-- A space of codimension at least d has fair mass at most 2^(−d). -/
theorem pivot_mass : ∀ (m d : ℕ) (V : Space m), finrank ℝ V + d ≤ m → fairMass V ≤ (1/2)^d := by
  sorry

/-- The list of Proposition 1 consists of the maximal spaces. None
contains another and each has weight one. -/
theorem retained_list :
    ∀ (D : Bool) (m k : ℕ),
      (∀ V : Space m, Admissible D ((1/2)^k) k V ↔ Maximal k V) ∧
      ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D ((1/2)^k) k L w →
        ∀ V ∈ L, (∀ U ∈ L, V ≤ U → U = V) ∧ w V = 1 := by
  sorry

/-- The transposed list has minimum codimension b = k+n−m. It is empty for
m < n. Both lists for the next tail are empty in every shape. -/
theorem empty_lists :
    ∀ (D : Bool) (m n k : ℕ), m ≤ n →
      (m < n → ∀ U : Space n, ¬ Admissible D ((1/2)^k) (k+(n-m)) U) ∧
      (∀ V : Space m, ¬ Admissible D ((1/2)^k) (k+1) V) ∧
      (∀ U : Space n, ¬ Admissible D ((1/2)^k) (k+(n-m)+1) U) := by
  sorry

/-- The admissibility condition 2^(1−a−b) ≤ θ at a = k, b = k+n−m and
θ = 2^(−k). It is strict except for m = n and k = 1. -/
theorem strict_cutoff :
    ∀ m n k : ℕ, 1 ≤ k → m ≤ n →
      (1/2:ℝ)^(k+(k+(n-m))-1) ≤ (1/2)^k ∧
      ((1/2:ℝ)^(k+(k+(n-m))-1) = (1/2)^k ↔ m = n ∧ k = 1) := by
  sorry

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

/-- The two lists exist, and together have O(n^(2k)) members. -/
theorem list_size :
    ∀ k : ℕ, ∃ K : ℝ, ∀ m n : ℕ, m ≤ n → 1 ≤ n →
      ∃ (R : Finset (Space m)) (C : Finset (Space n)), Lists k R C ∧
        (R.card + C.card : ℝ) ≤ K * (n:ℝ)^(2*k) := by
  sorry

/-- The expected count of a selection. A selection of one member shows that
each has probability 2^(−kn). -/
theorem expectation_value :
    ∀ (m n k : ℕ) (R F : Finset (Space m)) (C G : Finset (Space n)),
      Lists k R C → F ⊆ R → G ⊆ C →
        expectation F G = ((F.card : ℝ) + G.card) * (1/2)^(k*n) := by
  sorry

/-- Deeper deficiencies keep a smaller base after multiplication by the
size of the list. -/
theorem deeper_tail :
    ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ γ < (1/2)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, k < m → m ≤ n →
        ∀ (R : Finset (Space m)) (C : Finset (Space n)), Lists k R C →
          fairProbability m n (fun A => A.rank + k < m) ≤ γ^n ∧
          ((R.card : ℝ) + C.card) * fairProbability m n (fun A => A.rank + k < m) ≤ γ^n := by
  sorry

/-- At exact deficiency an occurring space of codimension k is the column
span. Two spaces on one side therefore cannot both occur. -/
theorem column_span :
    ∀ (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (V : Space m),
      A.rank + k = m → finrank ℝ V + k = m → Occurs V A →
        V = Submodule.span ℝ (Set.range fun j i => A i j) := by
  sorry

/-- An upper bound for fixed systems on both sides of a square. The column
system costs 2^(−k(n−k)) on n−k rows and the row system prescribes the other
kn signs. -/
theorem opposite_sides :
    ∀ (n k : ℕ) (V U : Space n), finrank ℝ V + k ≤ n → finrank ℝ U + k ≤ n →
      fairProbability n n (fun A => Occurs V A ∧ Occurs U Aᵀ) ≤
        (1/2)^(k*(n-k)) * (1/2)^(k*n) := by
  sorry

/-- The estimate Δ = O(η^n) with η < 2^(−k), uniformly in the short side. -/
theorem expected_loss :
    ∀ k : ℕ, 1 ≤ k → ∃ η : ℝ, 0 < η ∧ η < (1/2)^k ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, k < m → m ≤ n →
        ∀ (R : Finset (Space m)) (C : Finset (Space n)), Lists k R C →
          0 ≤ loss k R C ∧ loss k R C ≤ η^n := by
  sorry

/-- The pointwise comparison for a selection inside the full list. It holds
for every real matrix and any two lists. -/
theorem pointwise :
    ∀ (m n k : ℕ) (R F : Finset (Space m)) (C G : Finset (Space n))
      (A : Matrix (Fin m) (Fin n) ℝ), F ⊆ R → G ⊆ C →
        (0:ℝ) ≤ count F G A - (if Unique k R F C G A then 1 else 0) ∧
        (count F G A : ℝ) - (if Unique k R F C G A then 1 else 0) ≤
          2 * (count R C A - (if A.rank + k = m ∧ 0 < count R C A then 1 else 0)) := by
  sorry

/-- Both joint probabilities lie between that of the unique event and the
expected selected count, and these two differ by at most 2Δ. -/
theorem between :
    ∀ (m n k : ℕ) (R F : Finset (Space m)) (C G : Finset (Space n)),
      F ⊆ R → G ⊆ C → ∀ point : Bool,
        let J := fairProbability m n (Unique k R F C G)
        let a := fairProbability m n (fun A => Deficient point k A ∧ 0 < count F G A)
        let b := fairProbability m n (fun A => Deficient point k A ∧ Unique k R F C G A)
        (J ≤ a ∧ a ≤ expectation F G) ∧ (J ≤ b ∧ b ≤ expectation F G) ∧
          expectation F G - J ≤ 2 * loss k R C := by
  sorry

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

/-- A fixed pair of systems on opposite sides, in any shape and any
codimensions at least a and b. -/
theorem opposite_cost :
    ∀ (m n a b : ℕ) (V : Space m) (U : Space n),
      finrank ℝ V + a ≤ m → finrank ℝ U + b ≤ n →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
        probability m n ρ δ (fun A => Occurs V A ∧ Occurs U Aᵀ) ≤
          largest ρ δ ^ (a*n + b*(m-a)) := by
  sorry

/-- The cost u^(4n−4) in the proof of Proposition 5. -/
theorem opposite_cost_two :
    ∀ (n : ℕ) (V U : Space n), Maximal 2 V → Maximal 2 U →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
        probability n n ρ δ (fun A => Occurs V A ∧ Occurs U Aᵀ) ≤ largest ρ δ ^ (4*n-4) := by
  sorry

/-- The bound u ≤ 3/5 for a small zero window and large n. -/
theorem largest_bound :
    (3/5:ℝ)^4 < 1/4 ∧ ∀ L : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ L → largest ρ δ ≤ 3/5 := by
  sorry

/-- All pairs of maximal systems on opposite sides together. -/
theorem opposite_pairs :
    ∀ L : ℝ, ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ L →
        probability n n ρ δ (fun A => ∃ V U : Space n,
          Maximal 2 V ∧ Maximal 2 U ∧ Occurs V A ∧ Occurs U Aᵀ) ≤ γ^n := by
  sorry

/-- The bound for each selection, with powers of the actual masses. The
selections on the two sides can differ and may depend on n and the law. -/
theorem selection_errors :
    ∀ L : ℝ, ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ L → ∀ point : Bool,
        ∀ F G : Finset (Space n), (∀ V ∈ F, Maximal 2 V) → (∀ U ∈ G, Maximal 2 U) →
          |probability n n ρ δ (fun A => Deficient point 2 A ∧ 0 < count F G A) -
            (∑ V ∈ F, mass ρ δ V ^ n + ∑ U ∈ G, mass ρ δ U ^ n)| ≤ γ^n := by
  sorry

/-- The limits n^s (2^(s−1) w)^n → q^s exp(λt) for the four block masses. -/
theorem block_limits :
    ∀ (ρ δ : ℕ → ℝ) (y t : ℝ),
      Tendsto (fun n : ℕ => (n:ℝ) * ρ n - Real.log n) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ) * δ n ^ 2) atTop (𝓝 t) →
      let q := Real.exp (-y)
      let a := fun n => (1-ρ n)*(1/2+δ n)
      let b := fun n => (1-ρ n)*(1/2-δ n)
      Tendsto (fun n : ℕ => (n:ℝ)^2 * (2 * (ρ n^2 + a n^2 + b n^2))^n) atTop
        (𝓝 (q^2 * Real.exp (4*t))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2 * (2 * (ρ n^2 + 2 * a n * b n))^n) atTop
        (𝓝 (q^2 * Real.exp (-4*t))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^3 * (4 * (ρ n^3 + a n^3 + b n^3))^n) atTop
        (𝓝 (q^3 * Real.exp (12*t))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^3 * (4 * (ρ n^3 + a n * b n * (a n + b n)))^n) atTop
        (𝓝 (q^3 * Real.exp (-4*t))) := by
  sorry

/-! ## Surjections -/

/-- Maps from t labels onto a blocks. -/
theorem surjections :
    ∀ t a : ℕ, (univ.filter fun f : Fin t → Fin a => Function.Surjective f).card =
      a.factorial * Nat.stirlingSecond t a := by
  sorry

/-- The fraction of maps missing a label is at most a(1−1/a)^t. -/
theorem missed_labels :
    ∀ t a : ℕ, 1 ≤ a →
      ((univ.filter fun f : Fin t → Fin a => ¬ Function.Surjective f).card : ℝ) / a^t ≤
        a * (1 - 1/a)^t := by
  sorry

end FiniteMath.Verification.ExpansionLinkSteps
end
