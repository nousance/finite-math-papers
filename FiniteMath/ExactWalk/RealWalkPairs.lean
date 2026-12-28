module

public import FiniteMath.ExactWalk.Equality

@[expose] public section

/-!
# Signed pairs and the scalar field

Only one representative per pair is needed to span all the vectors.
Consequently a pairing independent over the rationals remains independent
over a larger field exactly when the dimension stays the same.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I : Type} {V : Type*} [AddCommGroup V]

/-- Up to zeros, the family consists of equal or opposite pairs with
linearly independent representatives. This permits the empty pairing. -/
def SignedPairs (K : Type*) [Field K] [Module K V] (a : I → V) : Prop :=
  ∃ (d : ℕ) (e : Fin d × Bool ↪ I),
    LinearIndependent K (fun i => a (e (i, false))) ∧
    (∀ i, a (e (i, true)) = a (e (i, false)) ∨ a (e (i, true)) = -a (e (i, false))) ∧
    ∀ j, j ∉ Set.range e → a j = 0

variable (K : Type*) [Field K] [Module K V]

private lemma pair_span_eq (a : I → V) {d : ℕ} (e : Fin d × Bool ↪ I)
    (hp : ∀ i, a (e (i, true)) = a (e (i, false)) ∨ a (e (i, true)) = -a (e (i, false)))
    (hz : ∀ j, j ∉ Set.range e → a j = 0) :
    Submodule.span K (Set.range (fun i => a (e (i, false)))) =
      Submodule.span K (Set.range a) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hmem (i : Fin d) : a (e (i, false)) ∈
        Submodule.span K (Set.range (fun i => a (e (i, false)))) :=
      Submodule.subset_span ⟨i, rfl⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨⟨i, t⟩, rfl⟩ := hj
      cases t
      · exact hmem i
      · rcases hp i with h | h
        · rw [h]
          exact hmem i
        · rw [h]
          exact Submodule.neg_mem _ (hmem i)
    · rw [hz j hj]
      exact Submodule.zero_mem _

private lemma pair_independent_iff (a : I → V) {d : ℕ} (e : Fin d × Bool ↪ I)
    (hp : ∀ i, a (e (i, true)) = a (e (i, false)) ∨ a (e (i, true)) = -a (e (i, false)))
    (hz : ∀ j, j ∉ Set.range e → a j = 0) :
    LinearIndependent K (fun i => a (e (i, false))) ↔
      d = Module.finrank K (Submodule.span K (Set.range a)) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
    pair_span_eq K a e hp hz]

lemma paired_iff_signedPairs {N : Type} [Fintype I] (A : Matrix N I ℚ) :
    Paired A ↔ SignedPairs ℚ A.col := by
  constructor
  · rintro ⟨e, hi, hp, hz⟩
    exact ⟨_, e, hi, hp, hz⟩
  · rintro ⟨d, e, hi, hp, hz⟩
    have hd : d = A.rank :=
      ((pair_independent_iff ℚ A.col e hp hz).mp hi).trans A.finrank_span_range_col.symm
    subst d
    exact ⟨e, hi, hp, hz⟩

variable [Module ℚ V] [Algebra ℚ K] [IsScalarTower ℚ K V]

/-- Restricting scalars to the rationals can increase the dimension of the
span of a finite family. A maximal independent subfamily over K certifies
the lower bound. -/
lemma span_finrank_le_rat [Fintype I] (a : I → V) :
    Module.finrank K (Submodule.span K (Set.range a)) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range a)) := by
  obtain ⟨J, f, hf, hspan, hi⟩ := exists_linearIndependent' K a
  let := Fintype.ofInjective f hf
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range a)
  rw [← hspan, finrank_span_eq_card hi, ← finrank_span_eq_card (hi.restrict_scalars' ℚ)]
  apply Submodule.finrank_mono
  exact Submodule.span_mono (Set.range_comp_subset_range _ _)

/-- The pairing criterion can be read over K by checking the rational
pairing and equality of the two dimensions. -/
lemma signedPairs_iff_rat (a : I → V) :
    SignedPairs K a ↔ SignedPairs ℚ a ∧
      Module.finrank K (Submodule.span K (Set.range a)) =
        Module.finrank ℚ (Submodule.span ℚ (Set.range a)) := by
  constructor
  · rintro ⟨d, e, hi, hp, hz⟩
    have hq := hi.restrict_scalars' ℚ
    refine ⟨⟨d, e, hq, hp, hz⟩, ?_⟩
    exact ((pair_independent_iff K a e hp hz).mp hi).symm.trans
      ((pair_independent_iff ℚ a e hp hz).mp hq)
  · rintro ⟨⟨d, e, hi, hp, hz⟩, hd⟩
    refine ⟨d, e, (pair_independent_iff K a e hp hz).mpr ?_, hp, hz⟩
    exact ((pair_independent_iff ℚ a e hp hz).mp hi).trans hd.symm

end LazyWalk.Exact
