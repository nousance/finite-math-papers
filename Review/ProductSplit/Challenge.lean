module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # A split graph above the four-term product

The vertex set decomposes into a clique of k vertices and a stable
set of q-1 vertices. Its incidence table uses every stable set and
every clique, including both empty sets. -/

noncomputable section
namespace FiniteMath.Verification.ProductSplit

open Finset
open scoped Classical

variable {V I J : Type}

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def Split (g : V → V → Prop) (C : Finset V) :=
  (∀ i j, g i j → g j i) ∧ (∀ i, ¬ g i i) ∧
  (∀ i ∈ C, ∀ j ∈ C, i ≠ j → g i j) ∧ (∀ i ∉ C, ∀ j ∉ C, ¬ g i j)

abbrev Stable (g : V → V → Prop) := {R : Finset V // ∀ i ∈ R, ∀ j ∈ R, ¬ g i j}

abbrev Clique (g : V → V → Prop) :=
  {D : Finset V // ∀ i ∈ D, ∀ j ∈ D, i ≠ j → g i j}

def board (g : V → V → Prop) : Matrix (Stable g) (Clique g) ℝ :=
  Matrix.of fun a b => if Disjoint a.val b.val then 1 else -1

def Embeds (M : Matrix I J ℝ) (g : V → V → Prop) :=
  ∃ (u : I ↪ Stable g) (v : J ↪ Clique g) (r : I → ℝ) (c : J → ℝ),
    (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
      ∀ i j, r i * (c j * M i j) = board g (u i) (v j)

def Band (h q k b : ℕ) :=
  5 ≤ q ∧ 1 ≤ k ∧ q+k = h+1 ∧ 3*(q+1)*2^k < 4*b ∧ b ≤ q*2^k

/-- An arbitrary reduced partial system above the threshold occurs
in a full table. The allowed band is determined by rank and width. -/
theorem completion [Fintype I] [Fintype J] (M : Matrix I J ℝ) (h : ℕ) (hs : 5 ≤ h)
    (sg : ∀ i j, M i j = 1 ∨ M i j = -1) (row : Distinct M.row) (col : Distinct M.col)
    (rank : M.rank ≤ h+1) (large : h+2 ≤ Fintype.card J)
    (order : Fintype.card J ≤ Fintype.card I)
    (high : (h+2)*3*2^(h-2) < Fintype.card I*Fintype.card J) :
    ∃ (q k : ℕ) (V : Type) (_ : Fintype V) (g : V → V → Prop) (C : Finset V),
      Fintype.card V = h ∧ Split g C ∧ C.card = k ∧ Embeds M g ∧
      Band h q k (Fintype.card J) ∧
      ∀ q' k', Band h q' k' (Fintype.card J) → q = q' ∧ k = k' := by
  sorry

/-- There is no further compatible projective sign row or column. -/
theorem maximal [Fintype V] (g : V → V → Prop) (C : Finset V) (part : Split g C) :
    (board g).rank = Fintype.card V + 1 ∧
    Distinct (board g).row ∧ Distinct (board g).col ∧
    (∀ x : Clique g → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
      x ∈ Submodule.span ℝ (Set.range (board g).row) →
      ∃ i : Stable g, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j, x j = s * board g i j) ∧
    (∀ x : Stable g → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
      x ∈ Submodule.span ℝ (Set.range (board g).col) →
      ∃ j : Clique g, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, x i = s * board g i j) := by
  sorry

def Pivot (A : I → J → ℝ) (i : I) (j : J) (g : V → V → Prop) :=
  ∃ (u : I ↪ Stable g) (v : J ↪ Clique g), ∀ x y,
    1 - 2*A x y = board g (u x) (v y) * board g (u x) (v j) *
      board g (u i) (v y) * board g (u i) (v j)

variable {d : ℕ}

abbrev plus (A : Set (Fin d → ℝ)) := insert (0 : Fin d → ℝ) A

def zero (A : Set (Fin d → ℝ)) : ↥(plus A) := ⟨0,Set.mem_insert _ _⟩

def entries (A B : Set (Fin d → ℝ)) (i : plus A) (j : plus B) : ℝ :=
  i.val ⬝ᵥ j.val

/-- The origins designate a pivot. This recovers the unmodified pairings,
including for sets which initially omitted their origins. -/
theorem binary (A B : Set (Fin d → ℝ)) (hs : 5 ≤ d)
    (ha : Submodule.span ℝ A = ⊤) (hb : Submodule.span ℝ B = ⊤)
    (pairs : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0 ∨ a ⬝ᵥ b = 1)
    (la : d+2 ≤ (plus A).ncard) (lb : d+2 ≤ (plus B).ncard)
    (high : (d+2)*3*2^(d-2) < (plus A).ncard * (plus B).ncard) :
    ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop) (C : Finset V),
      Split G C ∧ Fintype.card V = d ∧
      (Pivot (entries A B) (zero A) (zero B) G ∨ Pivot (entries B A) (zero B) (zero A) G) := by
  sorry

end FiniteMath.Verification.ProductSplit
