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

/-! # Finite examples of clique counts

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

/-- Three switches can give 4, 5, 6 or 8 settings but never 7. -/
theorem three_switches (y : ℕ) : Occurs 3 y ↔ y ∈ ({4, 5, 6, 8} : Finset ℕ) := by
  sorry

/-- On 13 vertices there are 396 cliques if all data bits are zero, and 414 if only the bit for
place 1 is on. Each bit for a place p changes the count by 2^p modulo 2^(p+1), and all residues
modulo 32 occur. -/
theorem thirteen :
    cliqueCount (blockExample 7 0) = 396 ∧ cliqueCount (blockExample 7 2) = 414 ∧
    (∀ w < 32, ∀ p < 5, w.testBit p = false →
      cliqueCount (blockExample 7 (w+2^p)) ≡ cliqueCount (blockExample 7 w) + 2^p [MOD 2^(p+1)]) ∧
    ∀ y, ∃ w < 32, cliqueCount (blockExample 7 w) ≡ y [MOD 32] := by
  sorry

/-- Replacing an edge by a vertex does not change the number of cliques. -/
theorem replacement {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (h : G.Adj x y) :
    cliqueCount (replace G x y) = cliqueCount G := by
  sorry

/-- One choice of data gives 586, which is 2026 modulo 32. With nine core vertices the count is
970. The three correcting vertices give a graph on 18 vertices with 2026 cliques, and four
replacements give one on 22 vertices. -/
theorem example_2026 : ∃ w < 32,
    cliqueCount (blockExample 7 w) = 586 ∧ 586 ≡ 2026 [MOD 32] ∧
    cliqueCount (blockExample 9 w) = 970 ∧ cliqueCount (corrected w) = 2026 ∧
    ∃ (x₁ y₁ : Fin 18) (x₂ y₂ : Fin 19) (x₃ y₃ : Fin 20) (x₄ y₄ : Fin 21),
      let G₁ := replace (corrected w) x₁ y₁
      let G₂ := replace G₁ x₂ y₂
      let G₃ := replace G₂ x₃ y₃
      (corrected w).Adj x₁ y₁ ∧ G₁.Adj x₂ y₂ ∧ G₂.Adj x₃ y₃ ∧ G₃.Adj x₄ y₄ ∧
        cliqueCount (replace G₃ x₄ y₄) = 2026 := by
  sorry

/-- The finite inequality of the paper. If the blocks cover the places below b, every y > n with
z + 1 binary digits is the number of cliques of a graph on n vertices. -/
theorem finite_inequality {n m z b : ℕ} {l : List (ℕ × ℕ × ℕ)} (hl : Tile m 0 l b) (hm : m < z)
    (small : parts l * 2^m ≤ 2^(z-1)) (room : (z-1)+extra l+(z-b+2) ≤ n) :
    ∀ y, n < y → 2^z ≤ y → y < 2^(z+1) → Occurs n y := by
  sorry

/-- The small construction. -/
theorem small_construction {n z : ℕ} (room : 2*z ≤ n) :
    ∀ y, n < y → 2^z ≤ y → y < 2^(z+1) → Occurs n y := by
  sorry

/-- The table. Every integer above n and below 2^E₀ occurs. -/
theorem table :
    (∀ y, 512 < y → y < 2^382 → Occurs 512 y) ∧
    (∀ y, 1024 < y → y < 2^869 → Occurs 1024 y) ∧
    (∀ y, 1153 < y → y < 2^997 → Occurs 1153 y) := by
  sorry

/-- The points of the cube on the subspace of a graph correspond to its cliques. -/
theorem graph_section {n : ℕ} (G : SimpleGraph (Fin n)) :
    Module.finrank ℝ (LinearMap.range (outputs G)) = n ∧
      points (LinearMap.range (outputs G)) = cliqueCount G := by
  sorry

/-- The example in dimension 1153. There are 27704 pairs, and the subspace lies in dimension
1153 + 27704 = 28857. -/
theorem large_section :
    (∃ G : SimpleGraph (Fin 1153), cliqueCount G = 10^300+2026 ∧ Fintype.card (Missing G) = 27704) ∧
    ∃ W : Submodule ℝ (Fin 28857 → ℝ), Module.finrank ℝ W = 1153 ∧ points W = 10^300+2026 := by
  sorry

/-- The main theorem as the paper states it, for the number of counts, for the end of the first
interval and for the number of binary places. -/
theorem main_form :
    HasForm (fun n => n - logb 2 #(spectrum n)) ∧ HasForm (fun n => n - logb 2 (endpoint n)) ∧
    HasForm (fun n => (n:ℝ) - width n) := by
  sorry

/-- The two expressions in the main theorem agree for every bounded term e. -/
theorem expansion {e : ℕ → ℝ} (he : e =O[atTop] fun _ => (1:ℝ)) :
    (fun n => (L n)^2/(2*(u n - v n + e n)) - (L n)^2/(2*u n) - (L n)^2*v n/(2*(u n)^2)) =O[atTop]
      fun n => (L n)^2/(u n)^2 := by
  sorry

end FiniteMath.Verification.CliqueExamples
