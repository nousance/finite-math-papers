module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Leading terms for the numbers of dense sections of the cube

For fixed `α > 1/8` the theorems count the integers at least `α * 2^k` that occur as
`|V ∩ {0,1}^n|` for real linear `V` of dimension `k`, those that occur as numbers of
independent sets of graphs on `k` vertices, and the difference. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLeading

open Finset Filter Module
open scoped Classical

/-- Sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- Numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- The members of a set of sizes that are at least `α * 2^k`. -/
def tail (S : ℕ → Set ℕ) (k : ℕ) (α : ℝ) : Set ℕ := {q ∈ S k | α * 2^k ≤ (q:ℝ)}

/-- How many sizes have density at least `α`. -/
def all (α : ℝ) (k : ℕ) : ℕ := (tail linearSizes k α).ncard

/-- How many of them graphs have. -/
def graph (α : ℝ) (k : ℕ) : ℕ := (tail graphs k α).ncard

/-- How many of them graphs miss. -/
def missed (α : ℝ) (k : ℕ) : ℕ := (tail linearSizes k α \ tail graphs k α).ncard

/-- `f k = O(k^e)`. -/
def BigO (e : ℕ) (f : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ᶠ k in atTop, f k ≤ C * k^e

/-- `f k = c * k^(e+1) + O(k^e)`. -/
def Leading (c : ℝ) (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |(f k : ℝ) - c * (k:ℝ)^(e+1)| ≤ C * (k:ℝ)^e

/-- `f k` lies between two positive multiples of `k^e` for large `k`. -/
def HasOrder (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k in atTop, (k+1)^e ≤ C*f k ∧ f k ≤ C*(k+1)^e

/-- Counts of a graph with two vertices next to `k - 2` isolated ones. -/
def free (k : ℕ) : Set ℕ :=
  {q | ∃ a b c, a + b + c ≤ k - 2 ∧ q = 2^(k-2) + 2^(a+c) + 2^(b+c) + 2^c}

/-- Sizes with leading term `3 * 2^(k-4)`. The three coefficients form a word. Four of the words
in `words` are counts of the graphs above with one edge added among the isolated vertices. -/
def balanced (W : Set (ℕ × ℕ × ℕ)) (k : ℕ) : Set ℕ :=
  {q | ∃ w ∈ W, ∃ a b c, a + b + c ≤ k - 4 ∧
    q = 3 * 2^(k-4) + w.1 * 2^(a+c) + w.2.1 * 2^(b+c) + w.2.2 * 2^c}

variable {α : ℝ}

theorem above_35_64 (lo : 35/64 < α) :
    BigO 0 (all α) ∧ ∀ k ≥ 6, tail linearSizes k α = tail graphs k α := by
  sorry

theorem above_1_2 (lo : 1/2 < α) (hi : α ≤ 35/64) :
    BigO 0 (all α) ∧ BigO 0 (graph α) ∧ ∀ k ≥ 6, missed α k = 1 := by
  sorry

theorem above_3_8 (lo : 3/8 < α) (hi : α ≤ 1/2) :
    Leading 1 0 (all α) ∧ Leading 1 0 (graph α) ∧ BigO 0 (missed α) := by
  sorry

theorem above_5_16 (lo : 5/16 < α) (hi : α ≤ 3/8) :
    Leading 3 0 (all α) ∧ Leading 3 0 (graph α) ∧ BigO 0 (missed α) := by
  sorry

theorem above_1_4 (lo : 1/4 < α) (hi : α ≤ 5/16) :
    HasOrder 1 (all α) ∧ HasOrder 1 (graph α) ∧ HasOrder 1 (missed α) := by
  sorry

theorem above_3_16 (lo : 3/16 < α) (hi : α ≤ 1/4) :
    Leading (1/12) 2 (all α) ∧ Leading (1/12) 2 (graph α) ∧ BigO 2 (missed α) := by
  sorry

theorem above_5_32 (lo : 5/32 < α) (hi : α ≤ 3/16) :
    Leading (3/4) 2 (all α) ∧ Leading (5/12) 2 (graph α) ∧ Leading (1/3) 2 (missed α) := by
  sorry

theorem above_1_8 (lo : 1/8 < α) (hi : α ≤ 5/32) :
    HasOrder 3 (all α) ∧ HasOrder 3 (graph α) ∧ HasOrder 3 (missed α) := by
  sorry

/-- Above three sixteenths all but quadratically many sizes belong to one family of graphs. -/
theorem free_case (lo : 3/16 < α) (hi : α ≤ 1/4) :
    (∀ k ≥ 2, free k ⊆ graphs k) ∧ BigO 2 fun k => (tail linearSizes k α \ free k).ncard := by
  sorry

/-- Above five thirty-seconds all but quadratically many sizes lie in `free` or in one of eight more
families, and the sizes of graphs in `free` or in four of these. Exchanging `a` and `b` identifies
two of the eight words with two others, and one of the four with another. -/
theorem words (lo : 5/32 < α) (hi : α ≤ 3/16) :
    (∀ k ≥ 4, balanced {(1,1,1),(3,1,1),(1,3,1),(3,3,3)} k ⊆ graphs k) ∧
    BigO 2 (fun k => (tail graphs k α \
      (free k ∪ balanced {(1,1,1),(3,1,1),(1,3,1),(3,3,3)} k)).ncard) ∧
    BigO 2 (fun k => (tail linearSizes k α \
      (free k ∪ balanced {w | w.1 ∈ ({1,3} : Set ℕ) ∧ w.2.1 ∈ ({1,3} : Set ℕ) ∧
        w.2.2 ∈ ({1,3} : Set ℕ)} k)).ncard) := by
  sorry

end FiniteMath.Verification.CubeSectionLeading
