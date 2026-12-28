module

public import FiniteMath.LazyWalk.LazyOperator

@[expose] public section

/-!
# Choosing two successive bases of the parity vectors

Select a basis from the entire list, delete it, then select a basis
from the remaining list. The second rank need not equal the first.
The last columns are represented in the second basis.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical BigOperators

variable {I E F R V T : Type} {k : ℕ}

abbrev left (e : E ⊕ F ⊕ R ≃ I) (a : I → T) : E → T :=
  fun i => a (e (.inl i))

abbrev middle (e : E ⊕ F ⊕ R ≃ I) (a : I → T) : F → T :=
  fun i => a (e (.inr (.inl i)))

abbrev right (e : E ⊕ F ⊕ R ≃ I) (a : I → T) : R → T :=
  fun i => a (e (.inr (.inr i)))

/-- Reassemble arbitrarily labeled columns from their three independent blocks. -/
def assemble (e : E ⊕ F ⊕ R ≃ I) :
    ((E → T) × (F → T) × (R → T)) ≃ (I → T) where
  toFun x i := Sum.elim x.1 (Sum.elim x.2.1 x.2.2) (e.symm i)
  invFun x := (left e x, middle e x, right e x)
  left_inv x := by
    rcases x with ⟨x, y, z⟩
    simp [funext_iff, left, middle, right]
  right_inv x := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases j with j | j | j <;> simp [left, middle, right]

@[simp] lemma assemble_apply (e : E ⊕ F ⊕ R ≃ I) (x : E → T) (y : F → T) (z : R → T)
    (i : E ⊕ F ⊕ R) :
    assemble e (x, y, z) (e i) = Sum.elim x (Sum.elim y z) i := by
  simp [assemble]

section Field
variable [AddCommGroup V] [Module Bit V]

lemma bitSum_linear [Fintype I] (a : I → V) (x : I → Bit) :
    bitSum a x = Fintype.linearCombination Bit a x := by
  rw [bitSum, Fintype.linearCombination_apply]
  apply sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul Bit, ZMod.natCast_zmod_val]

lemma bitSum_injective [Fintype I] {a : I → V} (h : LinearIndependent Bit a) :
    Function.Injective (bitSum a) := by
  simpa only [funext (bitSum_linear a)] using h.fintypeLinearCombination_injective

private lemma select_block (c : I → V) :
    ∃ S : Set I, LinearIndependent Bit (fun i : S => c i) ∧
      Submodule.span Bit (Set.range (fun i : S => c i)) =
        Submodule.span Bit (Set.range c) := by
  obtain ⟨κ, f, hf, hspan, hind⟩ := exists_linearIndependent' Bit c
  let e := Equiv.ofInjective f hf
  have he : c ∘ f = (fun i : Set.range f => c i) ∘ e := rfl
  rw [he, e.surjective.range_comp] at hspan
  rw [he] at hind
  exact ⟨Set.range f, (linearIndependent_equiv e).mp hind, hspan⟩

end Field

/-- The last block is represented on the bits of the second block. -/
theorem two_bases [Fintype I] (c : I → Fin k → Bit)
    (hc : Submodule.span Bit (Set.range c) = ⊤) :
    ∃ (r l : ℕ) (e : Fin k ⊕ Fin r ⊕ Fin l ≃ I) (d : Fin l → Fin r → Bit),
       r ≤ k ∧ LinearIndependent Bit (left e c) ∧ LinearIndependent Bit (middle e c) ∧
       ∀ i, bitSum (middle e c) (d i) = right e c i := by
  obtain ⟨S, hS, hspan⟩ := select_block c
  have hcard : Fintype.card S = k := by
    have h := Module.finrank_eq_card_basis (Module.Basis.mk hS (hspan.trans hc).ge)
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  let c' : (Sᶜ : Set I) → Fin k → Bit := fun i => c i
  obtain ⟨T, hT, hTspan⟩ := select_block c'
  let r := Fintype.card T
  let l := Fintype.card (Tᶜ : Set (Sᶜ : Set I))
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let eT : Fin r ≃ T := (Fintype.equivFin T).symm
  let eU : Fin l ≃ (Tᶜ : Set (Sᶜ : Set I)) := (Fintype.equivFin _).symm
  let e := (Equiv.sumCongr eS ((Equiv.sumCongr eT eU).trans
    (Equiv.Set.sumCompl T))).trans (Equiv.Set.sumCompl S)
  have hp (i : Fin l) : right e c i ∈ Submodule.span Bit (Set.range (middle e c)) := by
    change c' (eU i) ∈ Submodule.span Bit (Set.range ((fun j : T => c' j) ∘ eT))
    rw [eT.surjective.range_comp, hTspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  simp_rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hp
  choose d hd using hp
  refine ⟨r, l, e, d, ?_, hS.comp eS eS.injective, hT.comp eT eT.injective, ?_⟩
  · simpa only [Module.finrank_pi, Fintype.card_fin] using hT.fintype_card_le_finrank
  · exact fun i => (bitSum_linear _ _).trans (hd i)

end LazyWalk
