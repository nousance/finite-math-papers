module

public import Review.BinaryProductProof.SplitModel

@[expose] public section

/-! # Stable sets and cliques of a split graph -/

noncomputable section
namespace SignProjection.Split

open Finset
open scoped Classical

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ i j, adj i j → adj j i
  irrefl : ∀ i, ¬ adj i i
  parts : ∃ C : Finset V, (∀ i ∈ C, ∀ j ∈ C, i ≠ j → adj i j) ∧
    ∀ i ∉ C, ∀ j ∉ C, ¬ adj i j

variable {V I J : Type}

abbrev Stable (G : Graph V) := {R : Finset V // ∀ i ∈ R, ∀ j ∈ R, ¬ G.adj i j}

abbrev Clique (G : Graph V) := {D : Finset V // ∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.adj i j}

def board (G : Graph V) : Matrix (Stable G) (Clique G) ℝ :=
  Matrix.of fun a b => if Disjoint a.val b.val then 1 else -1

def Embeds (M : Matrix I J ℝ) (G : Graph V) :=
  ∃ (u : I ↪ Stable G) (v : J ↪ Clique G) (r : I → ℝ) (c : J → ℝ),
    (∀ i, IsSign (r i)) ∧ (∀ j, IsSign (c j)) ∧
      ∀ i j, r i * (c j * M i j) = board G (u i) (v j)

end SignProjection.Split
