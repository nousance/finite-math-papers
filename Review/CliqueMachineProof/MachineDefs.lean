module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # The definitions of the statement file `CliqueMachine` -/

noncomputable section
namespace FiniteMath.Verification.CliqueMachine

open Finset Filter Real Computability Turing
open scoped Classical

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

def overhead (s g : ℕ) : ℕ := 2*g + 4*2^s
def buffer (N s g : ℕ) : ℕ := N + overhead s g + 2*(N+s+2*overhead s g+g+1)+1
/-- Vertices that the construction uses beyond the length of the target. -/
def reserve (N s g : ℕ) : ℕ :=
  g + N*(N+s+2*overhead s g)/(2*s) + buffer N s g + 4*2^s*g + 3

/-- The hypotheses of the finite theorem on intervals of counts, for some parameters t, N, g, s. -/
def InRange (n y : ℕ) : Prop :=
  ∃ t N g s : ℕ, n ≤ 2^N ∧ N < 2^g ∧ 0 < s ∧ 0 < g ∧ t + reserve N s g ≤ n ∧ n < y ∧ y ≤ 2^t

/-- The pairs (n, y) in this range. Nothing is claimed about a machine on other inputs. -/
abbrev Input : Type := {a : ℕ × ℕ // InRange a.1 a.2}

/-- A number n together with a graph on the vertices 0, ..., n-1. -/
abbrev Graph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- The graph has n vertices and y cliques. -/
def Solves (G : Graph) (a : Input) : Prop := G.1 = a.1.1 ∧ cliqueCount G.2 = a.1.2

/-- The adjacency matrix, row after row. -/
def matrix (G : Graph) : List Bool :=
  (List.finRange G.1).flatMap fun i => (List.finRange G.1).map fun j => decide (G.2.Adj i j)

/-- First n in unary, then y in binary. The length lies between n and 2n+1. -/
def unary (a : Input) : List (Bool ⊕ Bool) := (encodingProd unaryEncodingNat encodingNatBool).encode a.1

/-- First n in binary, then y in binary. -/
def binary (a : Input) : List (Bool ⊕ Bool) := (encodingProd encodingNatBool encodingNatBool).encode a.1

/-- The number `d` agrees with the first two terms of the deficits, with explicit errors. -/
def Precise (n : ℕ) (d : ℝ) : Prop :=
  let L := logb 2 n
  let u := logb 2 L
  let v := logb 2 u
  0 < d ∧ |L^2/(2*d) - (u-v)| ≤ 512 ∧ |d - L^2/(2*u) - L^2*v/(2*u^2)| ≤ 1024*L^2/u^2

end FiniteMath.Verification.CliqueMachine
