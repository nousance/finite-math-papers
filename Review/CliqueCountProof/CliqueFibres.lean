module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open Finset
open scoped Classical
open SimpleGraph

/-!
# Counting all cliques through a fixed core

Every clique has an outside part and an arbitrary subset of the core vertices
adjacent to that part. We count the empty clique, including for an empty graph.
-/
namespace CliqueCounts

variable {V : Type*}

def common (G : SimpleGraph V) (C S : Finset V) : Finset V :=
  C.filter fun x => ∀ y ∈ S, G.Adj x y

@[simp] lemma mem_common {G : SimpleGraph V} {C S : Finset V} {x : V} :
    x ∈ common G C S ↔ x ∈ C ∧ ∀ y ∈ S, G.Adj x y := by
  simp [common]

lemma common_anti {G : SimpleGraph V} {C S T : Finset V} (h : S ⊆ T) :
    common G C T ⊆ common G C S := by
  intro x hx
  obtain ⟨hc,hx⟩ := mem_common.mp hx
  exact mem_common.mpr ⟨hc, fun i hi => hx i (h hi)⟩

variable [Fintype V]

def cliques (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun S => G.IsClique (S : Set V)

@[simp] lemma mem_cliques {G : SimpleGraph V} {S : Finset V} :
    S ∈ cliques G ↔ G.IsClique (S : Set V) := by
  simp [cliques]

def outside (G : SimpleGraph V) (C : Finset V) : Finset (Finset V) :=
  (cliques G).filter fun S => Disjoint S C

@[simp] lemma mem_outside {G : SimpleGraph V} {C S : Finset V} :
    S ∈ outside G C ↔ G.IsClique (S : Set V) ∧ Disjoint S C := by
  simp [outside]

theorem core_sum {G : SimpleGraph V} {C : Finset V} (hc : G.IsClique (C : Set V)) :
    #(cliques G) = ∑ S ∈ outside G C, 2 ^ #(common G C S) := by
  rw [card_eq_sum_card_fiberwise (f := fun T => T \ C) (t := outside G C)
    (s := cliques G) (by
      intro T hT
      have ht := mem_cliques.mp hT
      exact mem_outside.mpr ⟨ht.subset (by simpa only [coe_sdiff] using
        (Set.sdiff_subset : (T : Set V) \ (C : Set V) ⊆ (T : Set V))), sdiff_disjoint⟩)]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hs,hd⟩ := mem_outside.mp hS
  symm
  rw [← card_powerset]
  have out : ∀ A ∈ (common G C S).powerset, A ⊆ C := fun _ ha _ hx =>
    (mem_common.mp (mem_powerset.mp ha hx)).1
  apply card_bij (fun A _ => S ∪ A)
  · intro A hA
    apply mem_filter.mpr
    constructor
    · apply mem_cliques.mpr
      intro x hx y hy hne
      rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
      · exact hs h k hne
      · exact ((mem_common.mp (mem_powerset.mp hA k)).2 x h).symm
      · exact (mem_common.mp (mem_powerset.mp hA h)).2 y k
      · exact hc (out A hA h) (out A hA k) hne
    · ext i
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_right (mt (@out A hA i) h.2),
        fun h => ⟨Or.inl h, disjoint_left.mp hd h⟩⟩
  · intro A hA B hB he
    have recover : ∀ X ∈ (common G C S).powerset, (S ∪ X) ∩ C = X := by
      intro X hX
      ext i
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun f => disjoint_left.mp hd f h.2),
        fun h => ⟨Or.inr h, out X hX h⟩⟩
    rw [← recover A hA, ← recover B hB, he]
  · intro T hT
    obtain ⟨ht, rfl⟩ := mem_filter.mp hT
    refine ⟨T ∩ C, mem_powerset.mpr ?_, sdiff_union_inter T C⟩
    intro i hi
    obtain ⟨hi,ic⟩ := mem_inter.mp hi
    apply mem_common.mpr
    refine ⟨ic,fun j hj => ?_⟩
    obtain ⟨hj,hjc⟩ := mem_sdiff.mp hj
    exact mem_cliques.mp ht hi hj (fun eq => hjc (eq ▸ ic))

end CliqueCounts
