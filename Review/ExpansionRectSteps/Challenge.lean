module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The padding of rows and the two strips of fresh entries

Two steps in the proofs of the rank expansions for rectangular matrices. The first adds
independent rows while the number of columns stays fixed. The second tests the relations
of a square on the remaining columns and on the remaining rows. Relations and ranks are
defined for arbitrary real matrices. The random matrix has independent entries 0, +1 and
−1 with masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectSteps

open Filter Module Finset
open scoped Classical Matrix

variable {m n l : ℕ}

/-! ## Relations and local witnesses -/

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

/-- The largest entry mass. -/
def largest (ρ δ : ℝ) : ℝ := max ρ (max ((1-ρ)*(1/2+δ)) ((1-ρ)*(1/2-δ)))

/-- The matrix of a sample. The sample lists the columns. -/
def matrix (x : Fin n → Fin m → Fin 3) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)

/-- The mean of f for independent entries. -/
def mean (m n : ℕ) (ρ δ : ℝ) (f : Matrix (Fin m) (Fin n) ℝ → ℝ) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3, (∏ j, ∏ i, entry ρ δ (x j i)) * f (matrix x)

/-- The probability of E for independent entries. -/
def probability (m n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin m) (Fin n) ℝ → Prop) : ℝ :=
  mean m n ρ δ fun A => if E A then 1 else 0

/-- The probability that an independent column is orthogonal to u. -/
def zeroMass (ρ δ : ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ y : Fin m → Fin 3, if (∑ i, u i * ![(0:ℝ),1,-1] (y i)) = 0 then ∏ i, entry ρ δ (y i) else 0

/-- The exceptional event on a square. Some long left relation is orthogonal to a fresh
column with probability above p. -/
def Exceptional (ρ δ p : ℝ) (s : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ u : Fin m → ℝ, u ᵥ* W = 0 ∧ s < (support u).card ∧ p < zeroMass ρ δ u

/-- The spaces in the sum Z_θ(m,k,·). The grid is {−1,0,1} when D is true and {−1,1} when
D is false. The space is spanned by its grid points, has codimension at least k and has
mass at least θ under independent fair signs. -/
def Listed (D : Bool) (θ : ℝ) (k : ℕ) (V : Submodule ℝ (Fin m → ℝ)) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧
  θ ≤ (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-! ## Add rows while keeping all columns -/

/-- Extend a relation among the first m rows by zero coefficients. It is a relation of the
whole matrix with the same number of nonzero coefficients. -/
theorem pad_relation :
    ∀ (m r n : ℕ) (M : Matrix (Fin (m+r)) (Fin n) ℝ) (u : Fin m → ℝ),
      u ᵥ* M.submatrix (Fin.castAdd r) id = 0 →
        Fin.append u (0 : Fin r → ℝ) ᵥ* M = 0 ∧
        (support (Fin.append u (0 : Fin r → ℝ))).card = (support u).card := by
  sorry

/-- When the event holds for the first m rows, every completion by r rows has rank at most
t+r and satisfies the event with the same s. -/
theorem pad_rows :
    ∀ (m r n t s : ℕ) (M : Matrix (Fin (m+r)) (Fin n) ℝ),
      LongRelation t s (M.submatrix (Fin.castAdd r) id) → LongRelation (t+r) s M := by
  sorry

/-- Append n−h−t independent rows of the same law to t+a rows. The enlarged matrix has
n−h+a rows, its target rank is n−h, and the event became at least as likely. The number of
columns and the law are the same on both sides. -/
theorem padded_probability :
    ∀ (t a h n s : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → t+h ≤ n →
      (t+a)+(n-h-t) = n-h+a ∧ t+(n-h-t) = n-h ∧
      probability (t+a) n ρ δ (LongRelation t s) ≤
        probability (n-h+a) n ρ δ (LongRelation (n-h) s) := by
  sorry

/-- The example with θ = 1/8, where the least h is 4. A matrix with 40 rows and 100 columns
at target rank 38 is padded with 58 rows. The new target is 96, the row defect stays 2, and
the column defect drops from 62 to 4. -/
theorem padding_example :
    IsLeast {h : ℕ | 0 < h ∧ (1/2:ℝ)^h < 1/8} 4 ∧
    (40-38 = 2 ∧ 100-38 = 62 ∧ 98-96 = 2 ∧ 100-96 = 4) ∧
    (∀ (s : ℕ) (M : Matrix (Fin (40+58)) (Fin 100) ℝ),
      LongRelation 38 s (M.submatrix (Fin.castAdd 58) id) → LongRelation 96 s M) ∧
    ∀ (s : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
      probability 40 100 ρ δ (LongRelation 38 s) ≤
        probability 98 100 ρ δ (LongRelation 96 s) := by
  sorry

/-- The bound for all widths. One s₀, one base c below θ and one window serve every defect
a from 1 to h, every target with t+h ≤ n and every larger s. -/
theorem uniform_long :
    ∀ (θ : ℝ) (h : ℕ), 0 < h → (1/2:ℝ)^h < θ → ∀ T : ℝ,
      ∃ (s₀ : ℕ) (c ε : ℝ), 0 < c ∧ c < θ ∧ 0 < ε ∧
        ∀ᶠ n : ℕ in atTop, ∀ s a t : ℕ, s₀ ≤ s → 1 ≤ a → a ≤ h → t+h ≤ n →
          ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T →
            probability (t+a) n ρ δ (LongRelation t s) ≤ c^n := by
  sorry

/-- Defects a ≥ h. The list for the row sum is empty, and rank at most t on t+a rows
implies rank at most t on the first t+h of them. -/
theorem large_defects :
    ∀ (θ : ℝ) (h a : ℕ), (1/2:ℝ)^h < θ → ∀ ha : h ≤ a,
      (∀ (D : Bool) (m : ℕ) (V : Submodule ℝ (Fin m → ℝ)), ¬ Listed D θ a V) ∧
      (∀ (t n : ℕ) (A : Matrix (Fin (t+a)) (Fin n) ℝ), A.rank ≤ t →
        (A.submatrix (Fin.castLE (Nat.add_le_add_left ha t)) id).rank ≤ t) ∧
      ∀ (t n : ℕ) (ρ δ : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
        probability (t+a) n ρ δ (fun A => A.rank ≤ t) ≤
          probability (t+h) n ρ δ (fun A => A.rank ≤ t) := by
  sorry

/-! ## Two strips of fresh entries -/

/-- The rows r and the columns c select a square Q. The vectors U Q and V Q are chosen from
the square alone. The remaining columns meet the selected rows in one strip, and the
remaining rows meet the selected columns in a disjoint strip. Conditional on the square the
two families of tests are independent, one factor for each column or row outside the square.
An empty strip costs one. The corner outside both strips is not restricted. -/
theorem strips_independent :
    ∀ (m n l : ℕ) (r : Fin l ↪o Fin m) (c : Fin l ↪o Fin n) (ρ δ : ℝ)
      (P : Matrix (Fin l) (Fin l) ℝ → Prop) (U V : Matrix (Fin l) (Fin l) ℝ → Fin l → ℝ),
      probability m n ρ δ (fun A =>
        P (A.submatrix r c) ∧
        (∀ j, j ∉ Set.range c → ∑ i, U (A.submatrix r c) i * A (r i) j = 0) ∧
        (∀ i, i ∉ Set.range r → ∑ j, V (A.submatrix r c) j * A i (c j) = 0)) =
      mean l l ρ δ (fun Q => if P Q then
        zeroMass ρ δ (U Q) ^ (n-l) * zeroMass ρ δ (V Q) ^ (m-l) else 0) := by
  sorry

/-- The retained square event. The square is singular, every nonzero relation on either side
has more than s nonzero coefficients, and there is no zero line and no equal or opposite
pair of lines in either orientation. -/
def Retained (s : ℕ) (Q : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  Q.det = 0 ∧
  (∀ u, u ᵥ* Q = 0 → u ≠ 0 → s < (support u).card) ∧
  (∀ v, Q *ᵥ v = 0 → v ≠ 0 → s < (support v).card) ∧
  (∀ i, Q i ≠ 0 ∧ Qᵀ i ≠ 0) ∧
  ∀ i j, i ≠ j → Q i ≠ Q j ∧ Q i ≠ -Q j ∧ Qᵀ i ≠ Qᵀ j ∧ Qᵀ i ≠ -Qᵀ j

/-- Both exceptions have the same probability, by transposition. -/
theorem exceptions_equal :
    ∀ (l s : ℕ) (ρ δ p : ℝ),
      probability l l ρ δ (fun Q => Exceptional ρ δ p s Qᵀ) =
        probability l l ρ δ (Exceptional ρ δ p s) := by
  sorry

/-- One fixed position of the square. The square event holds, and every relation of the
square extends over its strip. The number e bounds the probability of an exception and u
that of the retained square event. -/
theorem fixed_square :
    ∀ (m n l s : ℕ) (r : Fin l ↪o Fin m) (c : Fin l ↪o Fin n) (ρ δ β e u : ℝ),
      0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → 0 ≤ β →
      probability l l ρ δ (Exceptional ρ δ (β^l) s) ≤ e →
      probability l l ρ δ (Retained s) ≤ u →
        probability m n ρ δ (fun A =>
          Retained s (A.submatrix r c) ∧
          (∀ w, w ᵥ* A.submatrix r c = 0 → w ᵥ* A.submatrix r id = 0) ∧
          (∀ w, A.submatrix r c *ᵥ w = 0 → A.submatrix id c *ᵥ w = 0)) ≤
        2*e + u * β^(l * ((m-l)+(n-l))) := by
  sorry

/-- The displayed bound, summed over all positions of the square. Here l = t+1 and
r = a+b−2. -/
theorem square_union :
    ∀ (t a b s : ℕ) (ρ δ β e u : ℝ), 0 < a → 0 < b → 2 ≤ s →
      0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → 0 ≤ β →
      let l := t+1
      probability l l ρ δ (Exceptional ρ δ (β^l) s) ≤ e →
      probability l l ρ δ (Retained s) ≤ u →
        probability (t+a) (t+b) ρ δ
          (fun A => A.rank ≤ t ∧ ¬ LocalWitness a s A ∧ ¬ LocalWitness b s Aᵀ) ≤
        ((t+a).choose l : ℝ) * ((t+b).choose l : ℝ) * (2*e + u * β^(l * (a+b-2))) := by
  sorry

/-- The conclusion for B = 2^(1−a−b) ≤ θ. Rank at most t without a local witness on either
side has probability at most c^t with one base c strictly below θ. -/
theorem no_witness_rate :
    ∀ (a b : ℕ), 0 < a → 0 < b → ∀ θ : ℝ, (1/2:ℝ)^(a+b-1) ≤ θ → ∀ T : ℝ,
      ∃ (s₀ : ℕ) (c ε : ℝ), 0 < c ∧ c < θ ∧ 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, s₀ ≤ s → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
          probability (t+a) (t+b) ρ δ
            (fun A => A.rank ≤ t ∧ ¬ LocalWitness a s A ∧ ¬ LocalWitness b s Aᵀ) ≤ c^t := by
  sorry

/-- Both local events. The space V has codimension at least a and restricts only the rows in
I, and U has codimension at least b and restricts only the columns in J. The strips I × Jᶜ
and Iᶜ × J give the bound with the largest entry mass. -/
theorem opposite_strips :
    ∀ (m n a b : ℕ) (V : Submodule ℝ (Fin m → ℝ)) (U : Submodule ℝ (Fin n → ℝ))
      (I : Finset (Fin m)) (J : Finset (Fin n)) (ρ δ : ℝ),
      0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 →
      finrank ℝ V + a ≤ m → (∀ i, i ∉ I → Pi.single i (1:ℝ) ∈ V) →
      finrank ℝ U + b ≤ n → (∀ j, j ∉ J → Pi.single j (1:ℝ) ∈ U) →
        probability m n ρ δ (fun A => (∀ j, (fun i => A i j) ∈ V) ∧ ∀ i, A i ∈ U) ≤
          largest ρ δ ^ (a * (n - J.card) + b * (m - I.card)) := by
  sorry

end FiniteMath.Verification.ExpansionRectSteps
end
