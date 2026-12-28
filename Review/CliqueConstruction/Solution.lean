module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.CliqueMoreProof.CliqueFinds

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

private theorem finds {p : Program} {n y : ℕ} (h : ∃ G : SimpleGraph (Fin n),
    #(univ.filter fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))) = y ∧
      ∀ i j : Fin n, G.Adj i j ↔ (p.run [n, y]).1.testBit (i*n+j)) : Finds p n y := by
  obtain ⟨G, h1, h2⟩ := h
  refine ⟨G, ?_, h2⟩
  rw [← h1]
  unfold cliqueCount
  congr

/-- One program works for all n and y in the finite theorem on intervals of counts. The bound for
the time holds for all inputs with y ≤ 2^n. The number of binary digits of n is `n.size`. -/
theorem construction : ∃ p : Program,
    (∀ n y : ℕ, 0 < n → y ≤ 2^n → (p.run [n, y]).2 ≤ 5*10^7 * n^5 * n.size^6) ∧
    ∀ {n t N g s y : ℕ}, n ≤ 2^N → N < 2^g → 0 < s → 0 < g → t + reserve N s g ≤ n →
      n < y → y ≤ 2^t → Finds p n y := by
  refine ⟨CliqueMore.Code.main, fun n y hn hy => CliqueMore.Code.main_time hn hy, ?_⟩
  intro n t N g s y hn hN hs _ ht lo hi
  exact finds (CliqueMore.Code.main_finds hn hN hs ht lo hi)

#print axioms construction

/-- In terms of n alone: the program covers all y up to 2^(n-D), where D has the same first two
terms as the deficits in the main theorem. -/
theorem construction_range : ∃ p : Program,
    (∀ n y : ℕ, 0 < n → y ≤ 2^n → (p.run [n, y]).2 ≤ 5*10^7 * n^5 * n.size^6) ∧
    ∃ D : ℕ → ℕ, ∀ᶠ n : ℕ in atTop, Precise n (D n) ∧
      ∀ y, n < y → y ≤ 2^(n - D n) → Finds p n y := by
  refine ⟨CliqueMore.Code.main, fun n y hn hy => CliqueMore.Code.main_time hn hy, ?_⟩
  obtain ⟨D, h⟩ := CliqueMore.Code.main_range
  exact ⟨D, h.mono fun n h => ⟨h.1, fun y lo hi => finds (h.2 y lo hi)⟩⟩

#print axioms construction_range

end FiniteMath.Verification.CliqueConstruction
