module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Conditioning

open Filter Finset Topology
open scoped Classical

/-! # Conditioning on the row deficiency of a fair sign rectangle

Every Boolean array represents one real sign matrix. The point flag
chooses exact deficiency and the other choice gives the upper tail.
A column lies in an allowed space precisely when it satisfies all the
associated row relations. The transposed test detects column relations.
-/

open scoped Matrix

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)
abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def matrix (x : Fin m → Fin n → Bool) : Board m n :=
  Matrix.of fun i j => if x i j then 1 else -1

def rankTest (point : Bool) (k : ℕ) (A : Board m n) : Prop :=
  if point then A.rank + k = m else A.rank + k ≤ m

def probability (E : Board m n → Prop) : ℝ :=
  (((univ : Finset (Fin m → Fin n → Bool)).filter fun x => E (matrix x)).card : ℝ) / 2^(m*n)

def conditional (point : Bool) (k : ℕ) (E : Board m n → Prop) : ℝ :=
  probability (fun A => rankTest point k A ∧ E A) /
    probability (m := m) (n := n) (rankTest point k)

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

/-- All distinct cube spans of codimension k accepting 2^(m-k) sign vectors. -/
def family (m k : ℕ) : Finset (Space m) :=
  let spaces := (univ : Finset (Finset (Fin m → Bool))).image
    fun S : Finset (Fin m → Bool) => Submodule.span ℝ (signs '' (S : Set (Fin m → Bool)))
  spaces.filter fun V => Module.finrank ℝ V + k = m ∧
    ((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card = 2^(Module.finrank ℝ V)

def colFamily (m n k : ℕ) : Finset (Space n) :=
  if m = n then family n k else ∅

def rowCount (F : Finset (Space m)) (A : Board m n) : ℕ :=
  (F.filter fun V => ∀ j, (fun i => A i j) ∈ V).card

def count (F : Finset (Space m)) (G : Finset (Space n)) (A : Board m n) : ℕ :=
  rowCount F A + rowCount G Aᵀ

/-- Exactly one labelled space occurs across the entire two-sided list.
It belongs to the requested selection and the deficiency is exactly k. -/
def selected (k : ℕ) (F : Finset (Space m)) (G : Finset (Space n)) (A : Board m n) : Prop :=
  rankTest true k A ∧ count (family m k) (colFamily m n k) A = 1 ∧ count F G A = 1

def matching (k : ℕ) (A : Board m n) : Prop :=
  ∃ e : Fin k × Bool ↪ Fin m, ∀ i,
    (∀ j, A (e (i,false)) j = A (e (i,true)) j) ∨
    (∀ j, A (e (i,false)) j = -A (e (i,true)) j)

def missing (k : ℕ) (A : Board m n) : Prop :=
  ¬ (matching k A ∨ (m = n ∧ matching k Aᵀ))

def fraction (m k : ℕ) : ℝ :=
  1 - (m.descFactorial (2*k) : ℝ) /
    (k.factorial * (2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ))

/-- Finite positivity, including shapes where the requested rank equals
the number of columns. -/
theorem positive (point : Bool) (m n k : ℕ) (hkm : k < m) (h : m-k ≤ n) :
    0 < probability (m := m) (n := n) (rankTest point k) := by
  sorry

/-- Choose any set of row witnesses and independently any set of allowed
column witnesses. One uniform error applies to ordinary occurrence and
to occurrence as the unique witness at the exact deficiency. -/
theorem selected_distribution (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n → ∀ point : Bool,
      ∀ (F : Finset (Space m)) (G : Finset (Space n)), F ⊆ family m k → G ⊆ colFamily m n k →
      let share := ((F.card : ℝ) + G.card) / ((family m k).card + ((colFamily m n k).card : ℝ))
      |conditional point k (selected k F G) - share| ≤ r^n ∧
      |conditional point k (fun A => 0 < count F G A) - share| ≤ r^n := by
  sorry

/-- The explicit matching estimate away from the single square endpoint
uses only the interior estimate. -/
theorem interior_pairs (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n → (2 ≤ k ∨ m < n) → ∀ point : Bool,
      |conditional point k (missing (m := m) (n := n) k) - fraction m k| ≤ r^n := by
  sorry

/-- A finite coefficient, including rectangles with too few rows to
fit a matching. The error is exponential in the longer side. -/
theorem matching_error (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n → ∀ point : Bool,
      |conditional point k (missing (m := m) (n := n) k) - fraction m k| ≤ r^n := by
  sorry

/-- At deficiency two the missing fraction reduces to one rational function. -/
theorem two_pairs :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, 2 < m → m ≤ n → ∀ point : Bool,
      |conditional point 2 (missing (m := m) (n := n) 2) - 4 / (3 * (m:ℝ) - 5)| ≤ r^n := by
  sorry

/-- One threshold on the shorter side. Both dimensions can grow at arbitrary
relative rates and the rank flag can change at each size. -/
theorem missing_limit (k : ℕ) (hk : 0 < k) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∀ point : Bool,
      |(m : ℝ) * conditional point k (missing (m := m) (n := n) k) -
        2 * (k : ℝ) * ((k : ℝ)-1) / 3| < ε := by
  sorry

end FiniteMath.Boundary.Verification.Conditioning
end
