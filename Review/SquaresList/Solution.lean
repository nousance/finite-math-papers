module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Review.SquaresCountProof.ListAnswer

@[expose] public section

/-! # A test for lists of vectors

Companion to Paper 8, What makes a dense random regular digraph singular?, the test for prescribed
lists. X is uniform among the binary tables of order n with all line sums a = pn, η ≤ p ≤ 1 - η, and
H is the binary entropy with the natural logarithm. An event is negligible if its probability is at
most exp(-nH - cn) for some c > 0 and all large n. Here c and the cutoff depend on η, j, ε only. -/

noncomputable section
namespace FiniteMath.Verification.SquaresList
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank deficiency D = m - rk X, with the rank over the reals. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- Some minor of order n - 2 of Z = X - p vanishes. -/
def MinorVanishes {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin (n - 2) ↪ Fin n, (Matrix.of fun i j => (if X (r i) (c j) then (1 : ℝ) else 0) - p).det = 0

/-- The event E: D = 1 and every minor of order n - 2 of Z is nonzero. -/
def Core {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  deficiency X = 1 ∧ ¬ MinorVanishes p X

/-- The row space and the column space of Z = X - p. -/
def rowSpace {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun i k => (if X i k then (1 : ℝ) else 0) - p)

def columnSpace {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun k i => (if X i k then (1 : ℝ) else 0) - p)

/-- The subspace contains a whole list of the collection. -/
def ContainsList {n j : ℕ} (L : Finset (Fin j → Fin n → ℚ)) (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ w ∈ L, ∀ l, (fun i => (w l i : ℝ)) ∈ V

/-- At most exp((jH - ε)n) lists of j independent rational vectors of sum zero are prescribed. It is
negligible that the event E holds and the row space contains a whole list, and likewise for the
column space. -/
theorem list_test {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) {j : ℕ} (hj : 1 ≤ j) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ L : Finset (Fin j → Fin n → ℚ), (#L : ℝ) ≤ Real.exp ((j * Real.binEntropy p - ε) * n) →
        (∀ w ∈ L, LinearIndependent ℚ w ∧ ∀ l, ∑ i, w l i = 0) →
          pr n n a a (fun X => Core p X ∧ ContainsList L (rowSpace p X)) ≤
              Real.exp (-(n * Real.binEntropy p) - c * n) ∧
            pr n n a a (fun X => Core p X ∧ ContainsList L (columnSpace p X)) ≤
              Real.exp (-(n * Real.binEntropy p) - c * n) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨c₁, h1, n₁, H1⟩ := SquaresCt.list_rows hη hη1 hε j
  obtain ⟨c₂, h2, n₂, H2⟩ := SquaresCt.list_columns hη hη1 hε j
  have mono : ∀ (c' : ℝ) (n : ℕ) (H : ℝ), min c₁ c₂ ≤ c' → Real.exp (-(n * H) - c' * n) ≤ Real.exp (-(n * H) - min c₁ c₂ * n) := by
    intro c' n H h; gcongr
  refine ⟨min c₁ c₂, by positivity, max n₁ n₂, fun n hn p p1 p2 a ha L hL good => ⟨?_, ?_⟩⟩
  · exact le_trans (H1 n (by omega) p p1 p2 a ha L hL good) (mono _ _ _ (min_le_left _ _))
  · exact le_trans (H2 n (by omega) p p1 p2 a ha L hL good) (mono _ _ _ (min_le_right _ _))

end FiniteMath.Verification.SquaresList
