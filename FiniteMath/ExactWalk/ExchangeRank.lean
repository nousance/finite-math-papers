module

public import FiniteMath.ExactWalk.Partition

@[expose] public section

/-!
# Retaining independent parity directions

Coordinates of the last columns in the second basis have the same rank
as the original parity columns. Keeping a subset of the second block in
the last block saves exactly its cardinality in the return exponent.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I : Type} {k r n : ℕ} {p : ℝ}

theorem exchange_rank_eq (a : I → Fin k → ℤ) (e : Split I k r n)
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (d : Fin n → Fin r → Bit)
    (hd : ∀ i, bitSum (middle e (residue 2 ∘ a)) (d i) = right e (residue 2 ∘ a) i) :
    parityRank a e = Module.finrank Bit (Submodule.span Bit (Set.range d)) := by
  let φ := Fintype.linearCombination Bit (middle e (residue 2 ∘ a))
  have hφ : right e (residue 2 ∘ a) = φ ∘ d := by
    funext i
    exact (hd i).symm.trans (bitSum_linear _ _)
  rw [parityRank, hφ, Set.range_comp, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective φ hF.fintypeLinearCombination_injective _).finrank_eq.symm

theorem exchange_rank_le (a : I → Fin k → ℤ) (e : Split I k r n)
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a)))
    (d : Fin n → Fin r → Bit)
    (hd : ∀ i, bitSum (middle e (residue 2 ∘ a)) (d i) = right e (residue 2 ∘ a) i) :
    parityRank a e ≤ r := by
  rw [exchange_rank_eq a e hF d hd]
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    (Submodule.span Bit (Set.range d)).finrank_le

variable {E F R A : Type}

/-- Keep the indicated second-block entries alongside the original last block. -/
def retained (e : E ⊕ F ⊕ R ≃ I) (U : Finset F) (a : I → A) :
    ↥U ⊕ R → A :=
  Sum.elim (fun i => middle e a i.val) (right e a)

/-- A product over the retained block separates into its two constituent products. -/
theorem retained_prod [Fintype R] (e : E ⊕ F ⊕ R ≃ I) (U : Finset F)
    (a : I → A) (g : A → ℝ) :
    (∏ i, g (retained e U a i)) =
      (∏ i ∈ U, g (middle e a i)) * ∏ i, g (right e a i) := by
  rw [Fintype.prod_sum_type]
  exact congrArg (fun x => x * ∏ i, g (right e a i))
    (Finset.prod_coe_sort U (fun i => g (middle e a i)))

/-- The omitted columns may all take the zero lazy step. -/
theorem restore_retained [Fintype I] [Fintype E] [Fintype F] [Fintype R] [AddCommGroup A]
    (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → A) (e : E ⊕ F ⊕ R ≃ I) (U : Finset F) :
    (1 - 2*p) ^ (Fintype.card E + Fintype.card F - U.card) *
      returnMass p (retained e U a) ≤ returnMass p a := by
  let f : ↥((U : Set F)ᶜ : Set F) ⊕ ↥U ≃ F :=
    (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (U : Set F))
  let v := (Equiv.sumAssoc _ _ R).symm.trans (Equiv.sumCongr f (Equiv.refl R))
  let e' := (Equiv.sumCongr (Equiv.refl E) v).trans e
  have hcard : Fintype.card (↥((U : Set F)ᶜ : Set F)) = Fintype.card F - U.card := by
    rw [Fintype.card_compl_set]
    simp
  have hr : right e' a = retained e U a := by
    funext i
    cases i <;> rfl
  have h := restore_mass hp hle a e'
  rw [hr, hcard] at h
  rw [Nat.add_sub_assoc (card_le_univ U)]
  exact h

end LazyWalk.Exact
