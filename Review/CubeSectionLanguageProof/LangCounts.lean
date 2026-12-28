module

public import Review.CubeSectionLanguageProof.LangFrame
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Facts on the counts of a language

A formula may use any finite set of variables: only the number of variables matters. The counts on
`k` variables are at most `2^k`, so they are finitely many. A variable that occurs in no constraint
doubles the count, and one unsatisfiable or empty formula gives the counts zero and `2^k`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical

variable {L : Set Relation}

/-- The solutions of constraints on the variables `Ω`, any finite type, are counted by a formula on
`|Ω|` variables. -/
theorem counts_of_type {Ω ι : Type} [Fintype Ω] [Fintype ι] {n : ℕ} (hn : Fintype.card Ω = n)
    (rel : ι → Relation) (hrel : ∀ t, rel t ∈ L) (var : ∀ t, Fin (rel t).arity → Ω) :
    #{x : Ω → ZMod 2 | ∀ t, (fun i => x (var t i)) ∈ (rel t).tuples} ∈ counts L n := by
  let e : Ω ≃ Fin n := Fintype.equivFinOfCardEq hn
  let g : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι, fun j => rel (g j), fun j i => e (var (g j) i)⟩, fun j => hrel _, ?_⟩
  refine card_bij' (fun x _ => x ∘ e.symm) (fun x _ => x ∘ e) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [Formula.solutions, mem_filter, mem_univ, true_and, Function.comp_apply,
      Equiv.symm_apply_apply]
    exact fun j => hx _
  · intro x hx
    simp only [Formula.solutions, mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    intro t
    obtain ⟨j, rfl⟩ := g.surjective t
    exact hx j
  · intro x _; funext i; simp
  · intro x _; funext i; simp

theorem count_le {k c : ℕ} (hc : c ∈ counts L k) : c ≤ 2^k := by
  obtain ⟨φ, -, rfl⟩ := hc
  calc #φ.solutions ≤ #(univ : Finset (Fin k → ZMod 2)) := card_le_univ _
    _ = 2^k := by rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem counts_finite (L : Set Relation) (k : ℕ) : (counts L k).Finite :=
  (Set.finite_Iic (2^k)).subset fun _ hc => count_le hc

/-- The empty formula has the count `2^k`. -/
theorem full_mem_counts (L : Set Relation) (k : ℕ) : 2^k ∈ counts L k := by
  refine ⟨⟨0, Fin.elim0, fun j => j.elim0⟩, fun j => j.elim0, ?_⟩
  have : (⟨0, Fin.elim0, fun j => j.elim0⟩ : Formula k).solutions = univ := by
    ext x; simp [Formula.solutions]
  rw [this, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end FiniteMath.Verification.CubeSectionLanguages.Lang
