module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! # Definitions for the finite examples

The small graphs in the paper on clique counts, the finite inequality behind its table for 512,
1024 and 1153 vertices, and the subspace of dimension 1153. At the end the main theorem in the form
in which the paper states it. All cliques are counted, with the empty one. -/

noncomputable section
namespace FiniteMath.Verification.CliqueExamples

open Finset Filter Real Asymptotics
open scoped Classical

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

/-- The integer y is the number of cliques of a graph on n vertices. -/
def Occurs (n y : ℕ) : Prop := ∃ G : SimpleGraph (Fin n), cliqueCount G = y

/-! ## The block with (a, ℓ, t, g) = (1, 1, 2, 1) -/

/-- A complete core on the first m vertices and k further vertices. The further vertex m + j is
adjacent to the smaller vertices in `below j`. -/
def withCore (m k : ℕ) (below : ℕ → Finset ℕ) : SimpleGraph (Fin (m+k)) :=
  SimpleGraph.fromRel fun x y => y < x ∧ (x.val < m ∨ y.val ∈ below (x.val-m))

/-- The vertex c if digit p of the data w is one. -/
def onBit (w p c : ℕ) : Finset ℕ := if w.testBit p then {c} else ∅

/-- The further vertices of the example. In the core, 0 and 1 are the offset, 2 belongs to the
position, 3 and 4 to the two checks, and 5 and 6 are the data vertices for r = 0 and r = 1. The
address of r = 0 has the position and the check for one, that of r = 1 the check for zero.
Digit p of w is the data bit for place p. -/
def exampleBelow (m w : ℕ) : ℕ → Finset ℕ
  | 0 => onBit w 0 0
  | 1 => {0, 1, 3, 4, 5}
  | 2 => {0, 1, 2, 4, 6, m+1}
  | 3 => {0, 1, 2, 3, 5, m+1, m+2}
  | 4 => {2, 3, 4, m+1, m+2, m+3} ∪ onBit w 1 5 ∪ onBit w 2 6
  | 5 => {0, 1, 2, 3, 4, m+1, m+2, m+3} ∪ onBit w 3 5 ∪ onBit w 4 6
  -- Three vertices that correct the count. They see 5, 9 and 9 core vertices.
  | 6 => range 5
  | _ => range 9

/-- A core of m vertices, a vertex for place 0 and the block for places 1 to 4. -/
def blockExample (m w : ℕ) : SimpleGraph (Fin (m+6)) := withCore m 6 (exampleBelow m w)

/-- The same on nine core vertices with the three correcting vertices. -/
def corrected (w : ℕ) : SimpleGraph (Fin 18) := withCore 9 9 (exampleBelow 9 w)

/-- Delete the edge xy and add a vertex, the last one, that sees the common neighbours of x and
y. -/
def replace {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : SimpleGraph (Fin (n+1)) :=
  SimpleGraph.fromRel fun a b =>
    (∃ i j : Fin n, a = i.castSucc ∧ b = j.castSucc ∧ G.Adj i j ∧ ¬(i = x ∧ j = y) ∧ ¬(i = y ∧ j = x)) ∨
    (a = Fin.last n ∧ ∃ j : Fin n, b = j.castSucc ∧ G.Adj x j ∧ G.Adj y j)

/-! ## The finite inequality -/

/-- A block with ℓ positions, t selectors and g pairs of checks that covers the places from a on
fits on m core vertices. The first case is a single vertex that sees a or a + 1 of them. -/
def Fits (m a ℓ t g : ℕ) : Prop :=
  (ℓ = 0 ∧ t = 1 ∧ g = 0 ∧ a+1 ≤ m) ∨
    (ℓ+1 ≤ 2^g ∧ 1 ≤ g ∧ g ≤ a ∧ 1 ≤ t ∧ a+(t+1)*2^ℓ+g-1 ≤ m)

/-- The blocks (ℓ, t, g) of the list cover the places a, …, b - 1 in this order. -/
def Tile (m : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Prop
  | a, [], b => a = b
  | a, (ℓ, t, g) :: l, b => Fits m a ℓ t g ∧ Tile m (a+t*2^ℓ) l b

/-- The number E in the paper. -/
def parts (l : List (ℕ × ℕ × ℕ)) : ℕ := (l.map fun p => (1+p.2.1)*2^(p.1+2*p.2.2)-1).sum
/-- The number X in the paper, of vertices in the blocks. -/
def extra (l : List (ℕ × ℕ × ℕ)) : ℕ := (l.map fun p => p.1+2*p.2.2+p.2.1).sum

/-! ## Sections of the cube -/

/-- The pairs of vertices that are not adjacent. -/
abbrev Missing {n : ℕ} (G : SimpleGraph (Fin n)) := {p : Fin n × Fin n // p.1 < p.2 ∧ ¬G.Adj p.1 p.2}

/-- Keep the inputs and add the output x i + x j for each pair of nonadjacent vertices. -/
def outputs {n : ℕ} (G : SimpleGraph (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Missing G → ℝ) where
  toFun x := Sum.elim x fun p => x p.1.1 + x p.1.2
  map_add' x y := by ext (i | p) <;> simp [add_add_add_comm]
  map_smul' c x := by ext (i | p) <;> simp [mul_add]

/-- The number of points of a subspace whose coordinates are all zero or one. -/
def points {ι : Type*} (W : Submodule ℝ (ι → ℝ)) : ℕ := {x | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard

/-! ## The form of the main theorem -/

/-- All clique counts of graphs on n vertices. -/
def spectrum (n : ℕ) : Finset ℕ := univ.image fun G : SimpleGraph (Fin n) => cliqueCount G

/-- The last integer t such that every integer from n + 1 to t occurs. -/
def endpoint (n : ℕ) : ℕ := Nat.findGreatest (fun t => ∀ y, n < y → y ≤ t → y ∈ spectrum n) (2^n)

/-- The largest b such that every residue class modulo 2^b contains a clique count. -/
def width (n : ℕ) : ℕ := Nat.findGreatest (fun b => ∀ y : ℕ, ∃ x ∈ spectrum n, x ≡ y [MOD 2^b]) n

def L (n : ℕ) : ℝ := logb 2 n
def u (n : ℕ) : ℝ := logb 2 (L n)
def v (n : ℕ) : ℝ := logb 2 (u n)

/-- The sequence d equals L²/(2(u - v + O(1))), and also L²/(2u) + L²v/(2u²) + O(L²/u²). -/
def HasForm (d : ℕ → ℝ) : Prop :=
  (∃ e : ℕ → ℝ, e =O[atTop] (fun _ => (1:ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, d n = (L n)^2/(2*(u n - v n + e n))) ∧
  (fun n => d n - (L n)^2/(2*u n) - (L n)^2*v n/(2*(u n)^2)) =O[atTop] fun n => (L n)^2/(u n)^2

end FiniteMath.Verification.CliqueExamples
