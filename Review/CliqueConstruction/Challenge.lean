module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Finding a graph with a prescribed number of cliques

A fixed program receives the numbers n and y and returns the adjacency matrix of a graph on n
vertices with exactly y cliques, for every y in the interval of the theorem on exact counts.
Its running time is polynomial in n. The programming language and the running time are defined
here. Every operation is charged for the binary digits of its numbers. -/

noncomputable section
namespace FiniteMath.Verification.CliqueConstruction

open Finset Filter Real
open scoped Classical

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

def overhead (s g : ℕ) : ℕ := 2*g + 4*2^s
def buffer (N s g : ℕ) : ℕ := N + overhead s g + 2*(N+s+2*overhead s g+g+1)+1
/-- Vertices that the construction uses beyond the length of the target. -/
def reserve (N s g : ℕ) : ℕ :=
  g + N*(N+s+2*overhead s g)/(2*s) + buffer N s g + 4*2^s*g + 3

/-- A small programming language. All values are natural numbers. A program reads its
variables from a list, and `var i` is entry `i` of the list, or zero beyond its end. -/
inductive Program
  | number (c : ℕ)
  | var (i : ℕ)
  | add (x y : Program)
  | sub (x y : Program)
  | mul (x y : Program)
  | div (x y : Program)
  | min (x y : Program)
  /-- One if `x < y`, otherwise zero. -/
  | less (x y : Program)
  /-- The product of `x` and `2^y`. -/
  | shift (x y : Program)
  /-- The binary digit of `x` at place `y`. -/
  | digit (x y : Program)
  /-- The number of binary digits. -/
  | length (x : Program)
  /-- The value of `x` if `c` is not zero, otherwise that of `y`. -/
  | choose (c x y : Program)
  /-- Run `body` with the value of `x` put in front of the list. -/
  | bind (x body : Program)
  /-- Start with `start` and replace the current value `count` times by that of `body`.
  Here `body` finds the current value and the number of rounds done in front of the list.
  A value above `bound` is replaced by `bound`. -/
  | iterate (count bound start body : Program)

/-- One plus the total number of binary digits. -/
def digits (values : List ℕ) : ℕ := 1 + (values.map Nat.size).sum

/-- The value of a program and its running time. An operation costs one plus the number of
binary digits of the numbers that it reads, and for `shift` also of the result. Multiplication
and division cost the square of this. A round of `iterate` costs one plus the digits of `count`,
of `bound`, of the round number and of the old and new values, besides the time for `body`. -/
def Program.run : Program → List ℕ → ℕ × ℕ
  | number c, _ => (c, digits [c])
  | var i, e => (e.getD i 0, digits [e.getD i 0])
  | add x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 + b.1, a.2 + b.2 + digits [a.1, b.1])
  | sub x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 - b.1, a.2 + b.2 + digits [a.1, b.1])
  | mul x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 * b.1, a.2 + b.2 + digits [a.1, b.1]^2)
  | div x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 / b.1, a.2 + b.2 + digits [a.1, b.1]^2)
  | min x y, e =>
    let a := x.run e
    let b := y.run e
    (Min.min a.1 b.1, a.2 + b.2 + digits [a.1, b.1])
  | less x y, e =>
    let a := x.run e
    let b := y.run e
    (if a.1 < b.1 then 1 else 0, a.2 + b.2 + digits [a.1, b.1])
  | shift x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 * 2^b.1, a.2 + b.2 + digits [a.1, b.1, a.1 * 2^b.1])
  | digit x y, e =>
    let a := x.run e
    let b := y.run e
    (if a.1.testBit b.1 then 1 else 0, a.2 + b.2 + digits [a.1, b.1])
  | length x, e =>
    let a := x.run e
    (a.1.size, a.2 + digits [a.1])
  | choose c x y, e =>
    let a := c.run e
    let b := if a.1 ≠ 0 then x.run e else y.run e
    (b.1, a.2 + b.2 + digits [a.1, b.1])
  | bind x body, e =>
    let a := x.run e
    let b := body.run (a.1 :: e)
    (b.1, a.2 + b.2 + digits [a.1, b.1])
  | iterate count bound start body, e =>
    let k := count.run e
    let m := bound.run e
    let a := start.run e
    let first := (Min.min a.1 m.1, k.2 + m.2 + a.2 + digits [k.1, m.1, a.1])
    let round := fun i (p : ℕ × ℕ) =>
      let b := body.run (p.1 :: i :: e)
      (Min.min b.1 m.1, p.2 + b.2 + digits [k.1, m.1, i, p.1, b.1])
    Nat.rec first round k.1

/-- With variables n and y, the program p returns the adjacency matrix of a graph on n vertices
with exactly y cliques: digit i n + j of the value says whether i and j are adjacent. -/
def Finds (p : Program) (n y : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), cliqueCount G = y ∧
    ∀ i j : Fin n, G.Adj i j ↔ (p.run [n, y]).1.testBit (i*n+j)

/-- The number `d` agrees with the first two terms of the deficits, with explicit errors. -/
def Precise (n : ℕ) (d : ℝ) : Prop :=
  let L := logb 2 n
  let u := logb 2 L
  let v := logb 2 u
  0 < d ∧ |L^2/(2*d) - (u-v)| ≤ 512 ∧ |d - L^2/(2*u) - L^2*v/(2*u^2)| ≤ 1024*L^2/u^2

/-- One program works for all n and y in the finite theorem on intervals of counts. The bound for
the time holds for all inputs with y ≤ 2^n. The number of binary digits of n is `n.size`. -/
theorem construction : ∃ p : Program,
    (∀ n y : ℕ, 0 < n → y ≤ 2^n → (p.run [n, y]).2 ≤ 5*10^7 * n^5 * n.size^6) ∧
    ∀ {n t N g s y : ℕ}, n ≤ 2^N → N < 2^g → 0 < s → 0 < g → t + reserve N s g ≤ n →
      n < y → y ≤ 2^t → Finds p n y := by
  sorry

/-- In terms of n alone: the program covers all y up to 2^(n-D), where D has the same first two
terms as the deficits in the main theorem. -/
theorem construction_range : ∃ p : Program,
    (∀ n y : ℕ, 0 < n → y ≤ 2^n → (p.run [n, y]).2 ≤ 5*10^7 * n^5 * n.size^6) ∧
    ∃ D : ℕ → ℕ, ∀ᶠ n : ℕ in atTop, Precise n (D n) ∧
      ∀ y, n < y → y ≤ 2^(n - D n) → Finds p n y := by
  sorry

end FiniteMath.Verification.CliqueConstruction
