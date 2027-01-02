module

public import Review.ExpansionLinkProof.Marginal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Signed triples against two signed pairs

The entries are independent. An entry is zero with probability `ρ`, and it is `1` or `-1` with
probabilities `(1-ρ)(1/2+δ)` and `(1-ρ)(1/2-δ)`. All ranks are over the reals. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkZeros

open Filter Finset Topology
open scoped Classical Matrix

abbrev Draw (n : ℕ) := Fin n → Fin n → Fin 3
abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def board (x : Draw n) : Board n := Matrix.of fun i j => ![0,1,-1] (x i j)

def probability (ρ δ : ℝ) (E : Board n → Prop) : ℝ :=
  ∑ x : Draw n, if E (board x) then ∏ i, ∏ j, ![ρ,(1-ρ)*(1/2+δ),(1-ρ)*(1/2-δ)] (x i j) else 0

/-- Row `j` is row `i` if `s` is true, and its negative otherwise. -/
def Copy (A : Board n) (i j : Fin n) (s : Bool) : Prop := ∀ l, A j l = (if s then 1 else -1) * A i l

/-- Three labels in increasing order, with the two relative signs. -/
def TripleAt (e : Fin 3 ↪o Fin n) (s t : Bool) (A : Board n) : Prop :=
  Copy A (e 0) (e 1) s ∧ Copy A (e 0) (e 2) t

/-- The three ways to split four labels into two pairs. -/
def split : Fin 3 → Fin 4 → Fin 4 := ![![0,1,2,3], ![0,2,1,3], ![0,3,1,2]]

def PairsAt (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool) (A : Board n) : Prop :=
  Copy A (e (split i 0)) (e (split i 1)) s ∧ Copy A (e (split i 2)) (e (split i 3)) t

/-- Some three rows or some three columns agree up to sign. -/
def HasTriple (A : Board n) : Prop := (∃ e s t, TripleAt e s t A) ∨ ∃ e s t, TripleAt e s t Aᵀ

/-- Two disjoint pairs of rows or two disjoint pairs of columns agree up to sign. -/
def HasPairs (A : Board n) : Prop := (∃ e i s t, PairsAt e i s t A) ∨ ∃ e i s t, PairsAt e i s t Aᵀ

/-- Deficiency exactly two, or at least two. -/
def Deficient (point : Bool) (A : Board n) : Prop :=
  if point then A.rank + 2 = n else A.rank + 2 ≤ n

/-- The masses of one column on a block: two equal labels, two opposite labels, three equal
labels, and three labels with one sign different from the other two. -/
def equalPair (ρ δ : ℝ) : ℝ := ρ^2 + ((1-ρ)*(1/2+δ))^2 + ((1-ρ)*(1/2-δ))^2
def oppositePair (ρ δ : ℝ) : ℝ := ρ^2 + 2*((1-ρ)*(1/2+δ))*((1-ρ)*(1/2-δ))
def constantTriple (ρ δ : ℝ) : ℝ := ρ^3 + ((1-ρ)*(1/2+δ))^3 + ((1-ρ)*(1/2-δ))^3
def mixedTriple (ρ δ : ℝ) : ℝ :=
  ρ^3 + ((1-ρ)*(1/2+δ))*((1-ρ)*(1/2-δ))*((1-ρ)*(1/2+δ) + (1-ρ)*(1/2-δ))

def P (n : ℕ) (ρ δ : ℝ) : ℝ := 6 * (n.choose 4 : ℝ) * (equalPair ρ δ ^ n + oppositePair ρ δ ^ n)^2
def T (n : ℕ) (ρ δ : ℝ) : ℝ :=
  2 * (n.choose 3 : ℝ) * (constantTriple ρ δ ^ n + 3 * mixedTriple ρ δ ^ n)

end FiniteMath.Verification.ExpansionLinkZeros
end
