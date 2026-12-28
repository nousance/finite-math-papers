module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-! # Many cliques and many stable sets, or many vertices and many facets

Among the graphs with `m` vertices and at least `x` cliques, a program finds the largest number
of stable sets, then the largest number of cliques. It also counts the isomorphism classes of
graphs with these two numbers and gives a construction of one of them. The empty set is
included in both counts. The program is written with operations on integers that are counted.
The same answer solves the problem for vertices and facets of two-level polytopes. -/

noncomputable section
namespace FiniteMath.Verification.ProductQuotas

open Set Module

def cliques {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsClique S}.ncard

def stableSets {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsIndepSet S}.ncard

/-- The pair `P(m, x)`: at least `x` cliques, then as many stable sets as possible, then as many
cliques as possible. -/
def Best (m x : ℕ) (p : ℕ × ℕ) : Prop :=
  x ≤ p.1 ∧ (∃ G : SimpleGraph (Fin m), (cliques G, stableSets G) = p) ∧
    ∀ G : SimpleGraph (Fin m), x ≤ cliques G →
      stableSets G < p.2 ∨ stableSets G = p.2 ∧ cliques G ≤ p.1

/-- The number of isomorphism classes of graphs with a given pair of numbers. -/
def graphClasses (m : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((fun G : SimpleGraph (Fin m) => {H : SimpleGraph (Fin m) | Nonempty (G ≃g H)}) ''
    {G | (cliques G, stableSets G) = p}).ncard

/-! ## Words -/

/-- The letter `true`, or `U`, adds a vertex that is joined to all earlier ones, and `false`, or
`I`, a vertex without neighbours. This is the effect on the two counts. -/
def step (x : Bool) (p : ℕ × ℕ) : ℕ × ℕ := if x then (2*p.1, p.2+1) else (p.1+1, 2*p.2)

/-- A word acts from left to right. -/
def run (w : List Bool) (p : ℕ × ℕ) : ℕ × ℕ := w.foldl (fun p x => step x p) p

/-- The graph of a word. The later one of two vertices decides whether they are joined. -/
def graph (w : List Bool) : SimpleGraph (Fin w.length) where
  Adj i j := i ≠ j ∧ w[max i.val j.val]? = some true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem words (w : List Bool) : (cliques (graph w), stableSets (graph w)) = run w (1,1) := by
  sorry

/-- The word with `k` letters and the given binary digits, the last letter being the last
digit. -/
def decode : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => decode k (n/2) ++ [decide (n % 2 = 1)]

/-! ## Counting operations -/

/-- A computation: its value, the number of its operations on integers, and the largest number
of binary digits of an integer that it forms. -/
def Cost (α : Type) := α × ℕ × ℕ

namespace Cost
variable {α : Type}
def value (x : Cost α) : α := x.1
def ops (x : Cost α) : ℕ := x.2.1
def digits (x : Cost α) : ℕ := x.2.2

/-- Two computations one after the other. -/
instance : Monad Cost where
  pure a := (a, 0, 0)
  bind x f := ((f x.value).value, x.ops + (f x.value).ops, max x.digits (f x.value).digits)
end Cost

/-- One operation with the integer `n` as its result. -/
def integer (n : ℕ) : Cost ℕ := (n, 1, Nat.size n)

/-- The operations. A shift multiplies by a power of two. -/
def add (a b : ℕ) : Cost ℕ := integer (a + b)
def sub (a b : ℕ) : Cost ℕ := integer (a - b)
def shift (a k : ℕ) : Cost ℕ := integer (a * 2^k)
def half (a : ℕ) : Cost ℕ := integer (a / 2)
def compare (a b : ℕ) : Cost Bool := (decide (a ≤ b), 1, 0)

/-! ## The program -/

/-- An answer `(c, s, n, w)`: the two numbers, the number of graphs up to isomorphism, and a
word, read as binary digits. -/
abbrev Answer := ℕ × ℕ × ℕ × ℕ

/-- `⌈x / 2^h⌉` for `h = 0, …, n`. -/
def halvings : ℕ → ℕ → Cost (List ℕ)
  | 0, x => pure [x]
  | n + 1, x => do
    let y ← add x 1
    let y ← half y
    let l ← halvings n y
    pure (x :: l)

/-- Reading a place in a list. -/
def look {α : Type} (l : List α) (i : ℕ) : Cost (Option α) := (l[i]?, 1, 0)

/-- The list of the values of `f` at `0, …, n - 1`. -/
def table {α : Type} (f : ℕ → Cost α) : ℕ → Cost (List α)
  | 0 => pure []
  | n + 1 => do
    let l ← table f n
    let a ← f n
    pure (l ++ [a])

def addUniversal : Option Answer → Cost (Option Answer)
  | none => pure none
  | some a => do
    let c ← shift a.1 1
    let s ← add a.2.1 1
    let w ← shift a.2.2.2 1
    let w ← add w 1
    pure (some ⟨c, s, a.2.2.1, w⟩)

def addIsolated : Option Answer → Cost (Option Answer)
  | none => pure none
  | some a => do
    let c ← add a.1 1
    let s ← shift a.2.1 1
    let w ← shift a.2.2.2 1
    pure (some ⟨c, s, a.2.2.1, w⟩)

/-- More stable sets are better, then more cliques. At a tie the numbers are added. -/
def choose : Option Answer → Option Answer → Cost (Option Answer)
  | none, b => pure b
  | some a, none => pure (some a)
  | some a, some b => do
    if ← compare a.2.1 b.2.1 then
      if ← compare b.2.1 a.2.1 then
        if ← compare a.1 b.1 then
          if ← compare b.1 a.1 then
            let n ← add a.2.2.1 b.2.2.1
            pure (some (a.1, a.2.1, n, a.2.2.2))
          else pure (some b)
        else pure (some a)
      else pure (some b)
    else pure (some a)

/-- One entry of the table for `k` vertices, from the table for `k - 1` vertices. -/
def entry (k : ℕ) (xs : List ℕ) (previous : List (List (Option Answer))) (h e : ℕ) :
    Cost (Option Answer) := do
  let y ← look xs h
  let x ← sub (y.getD 0) e
  let k1 ← add k 1
  if ← compare x k1 then
    let s ← shift 1 k
    pure (some ⟨k1, s, 1, 0⟩)
  else
    -- the last vertex is universal
    let h1 ← add h 1
    let z ← look xs h1
    let x ← add x 1
    let x ← half x
    let e1 ← sub (z.getD 0) x
    let row ← look previous h1
    let a ← look (row.getD []) e1
    let a ← addUniversal a.join
    -- the last vertex is isolated
    let e2 ← add e 1
    let row ← look previous h
    let b ← look (row.getD []) e2
    let b ← addIsolated b.join
    choose a b

/-- The tables for `0, …, k` vertices. Only the last one is kept. -/
def layers (m : ℕ) (xs : List ℕ) : ℕ → Cost (List (List (Option Answer)))
  | 0 => do
    let n ← add m 1
    table (fun h => table (entry 0 xs [] h) n) n
  | k + 1 => do
    let previous ← layers m xs k
    let n ← sub m k
    table (fun h => table (entry (k+1) xs previous h) n) n

/-- The best pair for graphs with `m` vertices and at least `x` cliques, the number of its
graphs and a word. -/
def quota (m x : ℕ) : Cost (Option Answer) := do
  let xs ← halvings m x
  let t ← layers m xs m
  let row ← look t 0
  let a ← look (row.getD []) 0
  pure a.join

/-- The program finds the best pair, the number of isomorphism classes at this pair and one word,
with `O ((m+1)^3)` operations on integers of `O (m+1)` binary digits. -/
theorem program : ∃ C : ℕ, ∀ m x : ℕ, x ≤ 2^m →
    (∃ c s n w : ℕ, (quota m x).value = some (c, s, n, w) ∧ Best m x (c, s) ∧
      n = graphClasses m (c, s) ∧ (decode m w).length = m ∧ run (decode m w) (1,1) = (c, s)) ∧
    (quota m x).ops ≤ C * (m+1)^3 ∧ (quota m x).digits ≤ C * (m+1) := by
  sorry

/-- For larger `x` there is no graph. -/
theorem missing {m x : ℕ} (h : 2^m < x) :
    (quota m x).value = none ∧ ∀ G : SimpleGraph (Fin m), cliques G < x := by
  sorry

/-! ## Two-level polytopes -/

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- A full-dimensional polytope: the hull of finitely many points that affinely span. -/
def Body (K : Set (Space d)) : Prop :=
  (∃ S : Finset (Space d), K = convexHull ℝ (S : Set (Space d))) ∧ affineSpan ℝ K = ⊤

def vertices (K : Set (Space d)) : Set (Space d) := K.extremePoints ℝ

/-- A nonempty intersection with a supporting hyperplane, of dimension `d - 1`. -/
def Facet (K F : Set (Space d)) : Prop :=
  F.Nonempty ∧ (∃ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) ∧ F = {x ∈ K | a ⬝ᵥ x = b}) ∧
    finrank ℝ (vectorSpan ℝ F) + 1 = d

def facets (K : Set (Space d)) : Set (Set (Space d)) := {F | Facet K F}

/-- Whenever a hyperplane cuts out a facet, all vertices lie on it or on one
parallel hyperplane. -/
def TwoLevel (K : Set (Space d)) : Prop :=
  Body K ∧ ∀ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) → Facet K {x ∈ K | a ⬝ᵥ x = b} →
    ∃ c, ∀ x ∈ vertices K, a ⬝ᵥ x = b ∨ a ⬝ᵥ x = c

def AffineEquivalent (K L : Set (Space d)) : Prop := ∃ e : Space d ≃ᵃ[ℝ] Space d, e '' K = L

/-- The point `(x, t)` in one more dimension. -/
def extend (x : Space d) (t : ℝ) : Space (d+1) := Fin.snoc (α := fun _ => ℝ) x t

/-- The product `Q × [-1, 1]`. -/
def prismOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  {z | ∃ x ∈ Q, ∃ t ∈ Icc (-1 : ℝ) 1, z = extend x t}

/-- The convex hull of `Q × {0}` and `{0} × [-1, 1]`. -/
def bipyramidOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  convexHull ℝ ({z | ∃ x ∈ Q, z = extend x 0} ∪ {z | ∃ t ∈ Icc (-1 : ℝ) 1, z = extend 0 t})

/-- The polytopes of a word: `U` is a prism and `I` a bipyramid. -/
inductive Built : List Bool → {d : ℕ} → Set (Space d) → Prop
  | segment : Built [] (d := 1) {x | x 0 ∈ Icc (-1 : ℝ) 1}
  | prism {w : List Bool} {d : ℕ} {Q : Set (Space d)} :
      Built w Q → Built (w ++ [true]) (prismOver Q)
  | bipyramid {w : List Bool} {d : ℕ} {Q : Set (Space d)} :
      Built w Q → Built (w ++ [false]) (bipyramidOver Q)

/-- Every word has a two-level polytope, with twice the numbers of the word. -/
theorem built (w : List Bool) : ∃ Q : Set (Space (w.length+1)), Built w Q ∧ TwoLevel Q ∧
    (vertices Q).ncard = 2 * (run w (1,1)).1 ∧ (facets Q).ncard = 2 * (run w (1,1)).2 := by
  sorry

/-- The number of affine classes of two-level polytopes with given numbers of vertices and
facets. -/
def polytopeClasses (d : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((fun K : Set (Space d) => {L : Set (Space d) | AffineEquivalent K L}) ''
    {K | TwoLevel K ∧ ((vertices K).ncard, (facets K).ncard) = p}).ncard

/-- For two-level polytopes of dimension `m + 1` with at least `v` vertices, the largest number
of facets and then the largest number of vertices are twice the best pair for `⌈v / 2⌉`. The
number of affine classes with these numbers is the number of isomorphism classes of graphs, and
every one of them has a polytope that is built from a word. -/
theorem polytopes {m v c s : ℕ} (h : Best m ((v+1)/2) (c, s)) :
    v ≤ 2*c ∧
    (∃ K : Set (Space (m+1)), TwoLevel K ∧ (vertices K).ncard = 2*c ∧ (facets K).ncard = 2*s) ∧
    (∀ K : Set (Space (m+1)), TwoLevel K → v ≤ (vertices K).ncard →
      (facets K).ncard < 2*s ∨ (facets K).ncard = 2*s ∧ (vertices K).ncard ≤ 2*c) ∧
    polytopeClasses (m+1) (2*c, 2*s) = graphClasses m (c, s) ∧
    ∀ K : Set (Space (m+1)), TwoLevel K → (vertices K).ncard = 2*c → (facets K).ncard = 2*s →
      ∃ (w : List Bool) (Q : Set (Space (m+1))), w.length = m ∧ run w (1,1) = (c, s) ∧
        Built w Q ∧ AffineEquivalent K Q := by
  sorry

end FiniteMath.Verification.ProductQuotas
