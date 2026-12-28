module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmTextFailProof.Final

@[expose] public section

/-! # Two stronger stability claims that fail

Paper 11, Section 9.10. Rank is over the rationals. A graph is a symmetric 0/1 matrix with zero
diagonal. In both statements at least `2^(F(n,t) - O(n))` matrices of rank at most `t` need `Ω(n²)`
edge edits to reach any graph of the proposed form. No outside theorem is assumed. -/

noncomputable section
namespace FiniteMath.Verification.SymmTextFail
open Finset
open scoped Classical

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- The matrices counted by `N(n, = t)`, `N(n, ≤ t)` and by `N₀`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

/-- The number of edge edits between two graphs: positions above the diagonal that differ. -/
def edits {n : ℕ} (X Y : Board n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ X p.1 p.2 ≠ Y p.1 p.2).card

/-- `Y` has a partition into at most `t` ordinary twin classes: two vertices of one class have the
same neighbours among all other vertices (adjacent twins are allowed). -/
def FewTwinClasses {n : ℕ} (Y : Board n) (t : ℕ) : Prop :=
  ∃ κ : Fin n → Fin t, ∀ u v, κ u = κ v → ∀ l, l ≠ u → l ≠ v → Y u l = Y v l

/-- The indicator of the pairs separated by the cut `D`. -/
def cutBit {n : ℕ} (D : Finset (Fin n)) (i j : Fin n) : Bool := (decide (i ∈ D) ^^ decide (j ∈ D))

/-- Some principal block of order `m` of the graph `Y` becomes empty after switching along a cut
`D`: inside the block `Y` is the graph of the cut. -/
def EmptyBlock {n : ℕ} (Y : Board n) (m : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧ ∃ D : Finset (Fin n), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Y i j = cutBit D i j

/-- High-rank phase, `t/n` in a compact interval inside `(4/5, 1)`: ordinary twin classes. There are
`2^(F(n,t) - O(n))` matrices of rank at most `t` at distance at least `c n²` from every graph with
a partition into at most `t` ordinary twin classes. They can be taken with zero diagonal. -/
theorem twins_fail (κ₀ κ₁ : ℝ) (h₀ : 4/5 < κ₀) (h₁ : κ₁ < 1) :
    ∃ c A : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ), n₀ ≤ n → κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      (2:ℝ)^(lead n t - A*n) ≤ ((family n t true false).filter fun X =>
        ∀ Y : Board n, Good Y true → FewTwinClasses Y t → c*(n:ℝ)^2 ≤ edits X Y).card := by
  exact FiniteMath.SymmText.twins_fail h₀ h₁

/-- Low-rank phase, `t/n` in a compact interval inside `(0, 4/5)`: switching a large block to empty.
There are `2^(F(n,t) - O(n))` matrices of rank at most `t` at distance at least `c n²` from every
graph in which some principal block of order `n - ⌊t/2⌋` is empty up to switching along a cut.
They can be taken with zero diagonal. -/
theorem blocks_fail (κ₀ κ₁ : ℝ) (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ c A : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ), n₀ ≤ n → κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      (2:ℝ)^(lead n t - A*n) ≤ ((family n t true false).filter fun X =>
        ∀ Y : Board n, Good Y true → EmptyBlock Y (n - t/2) → c*(n:ℝ)^2 ≤ edits X Y).card := by
  exact FiniteMath.SymmText.blocks_fail h₀ h₁

end FiniteMath.Verification.SymmTextFail
