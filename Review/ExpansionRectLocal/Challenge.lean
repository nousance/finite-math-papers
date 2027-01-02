module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Local rank loss, long relations and the deterministic deletion

Two estimates and the deletion argument inside the proofs of the rank
expansions for rectangular matrices. Matrices have m rows and n columns. Local witnesses
and relations are defined for arbitrary real matrices. The random matrix
has independent entries 0, +1 and −1 with masses ρ, (1−ρ)(1/2+δ) and
(1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectLocal

open Filter Module Finset
open scoped Classical Matrix

/-! ## Rows, relations and local witnesses -/

variable {m n : ℕ}

/-- The span of the full rows with labels in I. -/
def rowSpan (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (A.row '' (I : Set (Fin m)))

/-- Some set of at most k s full rows has rank at most its size minus k. -/
def LocalWitness (k s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ I : Finset (Fin m), I.card ≤ k * s ∧ finrank ℝ (rowSpan A I) + k ≤ I.card

/-- The labels with a nonzero coefficient. -/
def support (u : Fin m → ℝ) : Finset (Fin m) := univ.filter fun i => u i ≠ 0

/-- Rank at most t, and some left relation has more than s nonzero
coefficients. Shorter relations may coexist. -/
def LongRelation (t s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A.rank ≤ t ∧ ∃ u : Fin m → ℝ, u ᵥ* A = 0 ∧ s < (support u).card

/-! ## The entry law -/

/-- The masses of the letters 0, +1 and −1, in this order. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- Independent entries. The sample lists the columns. -/
def probability (m n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin m) (Fin n) ℝ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    if E (Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)) then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- The probability that an independent column is orthogonal to u. -/
def zeroMass (ρ δ : ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ y : Fin m → Fin 3, if (∑ i, u i * ![(0:ℝ),1,-1] (y i)) = 0 then ∏ i, entry ρ δ (y i) else 0

/-! ## The finite sum -/

/-- A space of allowed columns. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

/-- The grid is {−1,0,1} when D is true and {−1,1} when D is false. The
space is spanned by its grid points, has codimension at least k and has
mass at least B under independent fair signs. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧
  B ≤ (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-- The recursion for the weights, starting with the largest spaces. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧
  ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

/-- The mass of V under the actual product law. -/
def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3,
    if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then ∏ i, entry ρ δ (y i) else 0

/-- Z m k l is the weighted sum of the l-th powers of the actual masses
over the spaces of codimension at least k in dimension m. -/
def Represents (D : Bool) (B : ℝ) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m k : ℕ,
    (∃ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w) ∧
    ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w →
      ∀ (l : ℕ) (ρ δ : ℝ), Z m k l ρ δ = ∑ V ∈ L, w V * mass ρ δ V ^ l

/-! ## The support cap -/

/-- The sizes s ≥ 1 for which the central binomial bound on the mass of one
equation with s nonzero coefficients is at least 2^(−j). -/
def equationSizes (j : ℕ) : Set ℕ :=
  {s | 1 ≤ s ∧ (1/2:ℝ)^j ≤ (s.choose (s/2) : ℝ) / 2^s}

/-- The largest such size. -/
def ell (j : ℕ) : ℕ := sSup (equationSizes j)

/-- The largest value of d ell(H+1−d) over 1 ≤ d ≤ H. -/
def cap (H : ℕ) : ℕ := (Icc 1 H).sup fun d => d * ell (H+1-d)

/-- For j ≥ 1 the maximum in the definition of ell exists. -/
theorem ell_greatest : ∀ j : ℕ, 1 ≤ j → IsGreatest (equationSizes j) (ell j) := by
  sorry

/-- A label is active when its unit vector is not allowed. A listed space
of codimension d has at most d ell(H+1−d) active labels. -/
theorem active_labels :
    ∀ (θ : ℝ) (H : ℕ), 1 ≤ H → (1/2:ℝ)^H ≤ θ →
      ∀ (D : Bool) (m k : ℕ) (V : Space m), Admissible D θ k V →
        let d := m - finrank ℝ V
        d ≤ H ∧
        ((univ : Finset (Fin m)).filter fun i => Pi.single i (1:ℝ) ∉ V).card ≤ d * ell (H+1-d) := by
  sorry

/-- Estimate (2.1). The cap depends only on the cutoff. The constants c
and ε serve every height m ≤ n+k. -/
theorem local_estimate :
    ∀ (θ : ℝ) (H : ℕ), 1 ≤ H → (1/2:ℝ)^H ≤ θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ k s : ℕ, 0 < k → cap H ≤ s → ∀ T : ℝ,
          ∃ c ε : ℝ, 0 < c ∧ c < θ ∧ 0 < ε ∧
            ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n+k → ∀ ρ δ : ℝ,
              0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
                |probability m n ρ δ (fun A => A.rank + k ≤ m ∧ LocalWitness k s A) -
                  Z m k n ρ δ| ≤ c^n := by
  sorry

/-! ## Long relations and the omitted columns -/

/-- When the rank is at most t and there is no local witness of defect a,
some left relation is long. The entries are arbitrary real numbers. -/
theorem long_of_no_witness :
    ∀ (t a n s : ℕ) (A : Matrix (Fin (t+a)) (Fin n) ℝ),
      A.rank ≤ t → ¬ LocalWitness a s A → LongRelation t s A := by
  sorry

/-- The exceptional event on a retained block. Some long left relation is
orthogonal to a fresh column with probability above p. -/
def Exceptional (ρ δ p : ℝ) (s : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ u : Fin m → ℝ, u ᵥ* W = 0 ∧ s < (support u).card ∧ p < zeroMass ρ δ u

/-- The input from Paper 4, (10.1), with zero target. The support bound s
precedes β. The window and the threshold may depend on β. -/
theorem exceptional_rate :
    ∀ (a : ℕ) (T ξ : ℝ), 0 < ξ → ξ < 1 →
      ∃ s : ℕ, ∀ β : ℝ, 1/2 < β → β < 1 → ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
          probability (t+a) t ρ δ (Exceptional ρ δ (β^t) s) ≤ ξ^t := by
  sorry

/-- Estimate (3.1), for every size and with the exact exceptional
probability on a block with t columns. -/
theorem omitted_columns :
    ∀ (t a b s : ℕ) (ρ δ β : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → 0 ≤ β →
      probability (t+a) (t+b) ρ δ (LongRelation t s) ≤
        ((t+b).choose b : ℝ) *
          (probability (t+a) t ρ δ (Exceptional ρ δ (β^t) s) + β^(t*b)) := by
  sorry

/-- The consequence used for Theorems 1 and 3. One support bound s gives
every exponential base above 2^(−b). -/
theorem long_relation_rate :
    ∀ (a b : ℕ), 0 < a → 0 < b → ∀ T : ℝ,
      ∃ s : ℕ, ∀ c : ℝ, (1/2:ℝ)^b < c → ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
          probability (t+a) (t+b) ρ δ (LongRelation t s) ≤ c^t := by
  sorry

/-! ## The deterministic deletion -/

/-- No nonzero relation among the full rows in I has at most s nonzero
coefficients. -/
def NoShort (s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) : Prop :=
  ∀ u : Fin m → ℝ, support u ⊆ I → u ᵥ* A = 0 → u ≠ 0 → s < (support u).card

/-- One deletion. The retained rows are R. A short relation u among them
has a nonzero coefficient at i. Without row i the rows still span, and
the required defect of a local witness drops by one. -/
theorem delete_row :
    ∀ (m n k s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (R : Finset (Fin m)) (u : Fin m → ℝ) (i : Fin m),
      support u ⊆ R → u ᵥ* A = 0 → (support u).card ≤ s → u i ≠ 0 →
      (¬ ∃ I ⊆ R, I.card ≤ (k+1) * s ∧ finrank ℝ (rowSpan A I) + (k+1) ≤ I.card) →
        rowSpan A (R.erase i) = rowSpan A R ∧
        ¬ ∃ I ⊆ R.erase i, I.card ≤ k * s ∧ finrank ℝ (rowSpan A I) + k ≤ I.card := by
  sorry

/-- The common square. The rows r and the columns c are chosen separately
from the original matrix. Each family spans before intersection and has
only long relations. Relations of the singular square extend over the
whole strips. The square has no zero line and no equal or opposite pair
of lines. -/
theorem deterministic_square :
    ∀ (t a b s : ℕ), 0 < a → 0 < b → 2 ≤ s →
      ∀ A : Matrix (Fin (t+a)) (Fin (t+b)) ℝ,
        A.rank ≤ t → ¬ LocalWitness a s A → ¬ LocalWitness b s Aᵀ →
        ∃ (r : Fin (t+1) ↪o Fin (t+a)) (c : Fin (t+1) ↪o Fin (t+b)),
          (rowSpan A (univ.map r.toEmbedding) = rowSpan A univ ∧
            NoShort s A (univ.map r.toEmbedding)) ∧
          (rowSpan Aᵀ (univ.map c.toEmbedding) = rowSpan Aᵀ univ ∧
            NoShort s Aᵀ (univ.map c.toEmbedding)) ∧
          let Q := A.submatrix r c
          Q.det = 0 ∧
          (∀ u, u ᵥ* Q = 0 → u ᵥ* A.submatrix r id = 0) ∧
          (∀ v, Q *ᵥ v = 0 → A.submatrix id c *ᵥ v = 0) ∧
          (∀ u, u ᵥ* Q = 0 → u ≠ 0 → s < (support u).card) ∧
          (∀ v, Q *ᵥ v = 0 → v ≠ 0 → s < (support v).card) ∧
          (∀ i, Q i ≠ 0 ∧ Qᵀ i ≠ 0) ∧
          (∀ i j, i ≠ j → Q i ≠ Q j ∧ Q i ≠ -Q j ∧ Qᵀ i ≠ Qᵀ j ∧ Qᵀ i ≠ -Qᵀ j) := by
  sorry

end FiniteMath.Verification.ExpansionRectLocal
end
