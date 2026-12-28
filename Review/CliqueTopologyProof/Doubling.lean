module

public import Review.CliqueTopologyProof.Outside

@[expose] public section

/-! # One more vertex that is adjacent to all others -/

noncomputable section
namespace CliqueTopology

open Finset CliqueCounts
open scoped Classical

variable {V : Type*}

/-- The graph with one more vertex, adjacent to all others. -/
def cone (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | none, none => False
    | _, _ => True
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact G.adj_symm h⟩
  loopless := ⟨by rintro (_ | a) h; exacts [h, G.irrefl h]⟩

theorem cone_count [Fintype V] (G : SimpleGraph V) : #(cliques (cone G)) = #(cliques G) * 2 := by
  have hc : (cone G).IsClique (({none} : Finset (Option V)) : Set (Option V)) := by simp
  rw [core_sum hc]
  have h1 : ∀ S ∈ outside (cone G) {none}, 2^#(common (cone G) {none} S) = 2 := by
    intro S hS
    have h2 : common (cone G) {none} S = {none} := by
      refine Subset.antisymm common_sub fun x hx => mem_common.mpr ⟨hx, fun y hy => ?_⟩
      have h3 := disjoint_singleton_right.mp (mem_outside.mp hS).2
      rw [mem_singleton.mp hx]
      cases y with
      | none => exact absurd hy h3
      | some y => exact trivial
    rw [h2, card_singleton, pow_one]
  rw [sum_const_nat h1]
  congr 1
  symm
  refine card_bij (fun S _ => S.map Function.Embedding.some) ?_ (fun _ _ _ _ e => map_injective _ e) ?_
  · intro S hS
    refine mem_outside.mpr ⟨?_, by simp⟩
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact mem_cliques.mp hS ha hb fun e => hne (by rw [e])
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_outside.mp hT
    have h2 := disjoint_singleton_right.mp h2
    refine ⟨univ.filter fun a => some a ∈ T, mem_cliques.mpr ?_, ?_⟩
    · intro a ha b hb hne
      exact h1 (mem_filter.mp ha).2 (mem_filter.mp hb).2 fun e => hne (Option.some.inj e)
    · ext x
      cases x with
      | none => simpa using h2
      | some x => simp

theorem double {n k : ℕ} (h : k ∈ spectrum n) : k*2 ∈ spectrum (n+1) := by
  obtain ⟨G, he⟩ := mem_spectrum.mp h
  exact graph_mem (cone G) (by simp) ((cone_count G).trans (by rw [he]))

theorem doubles {n₀ k₀ n : ℕ} (h : k₀ ∈ spectrum n₀) (hn : n₀ ≤ n) : k₀*2^(n-n₀) ∈ spectrum n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n hn ih =>
    rw [show n+1-n₀ = n-n₀+1 by omega, pow_succ, ← mul_assoc]
    exact double ih

end CliqueTopology
