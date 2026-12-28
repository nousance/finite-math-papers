module

public import FiniteMath.ExactWalk.RealWalkPairs

@[expose] public section

/-!
# The comparison on finite families of vectors

Both laws use only sums and integer multiples. To represent an arbitrary
target, take rational coordinates on the span of the columns together
with the target. The exponent still counts only the column span.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I] {V : Type*} [AddCommGroup V] {p : ℝ}

/-- Probability of reaching b by fair signs on the indexed family a. -/
def vectorSignMass (a : I → V) (b : V) : ℝ :=
  (∑ x : I → Bit, if (∑ i, sign (x i) • a i) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Return mass with the two nonzero steps each of weight p. -/
def vectorLazyMass (p : ℝ) (a : I → V) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if (∑ i, jump (y i) • a i) = 0 then 1 else 0)

/-- The integer walk in a column space is the matrix-vector product. -/
lemma mulVec_intCast_eq_sum {K N : Type*} [Field K] (A : Matrix N I K) (x : I → ℤ) :
    A *ᵥ (fun i => (x i : K)) = ∑ i, x i • A.col i := by
  rw [Matrix.mulVec_eq_sum]
  simp only [op_smul_eq_smul, Int.cast_smul_eq_zsmul]
  rfl

variable [Module ℚ V]

omit [Fintype I] in
private lemma signedPairs_map {U : Type*} [AddCommGroup U] [Module ℚ U]
    (L : U →ₗ[ℚ] V) (hL : Function.Injective L) (a : I → U) :
    SignedPairs ℚ (L ∘ a) ↔ SignedPairs ℚ a := by
  have he (d : ℕ) (e : Fin d × Bool ↪ I) :
      LinearIndependent ℚ (fun i => L (a (e (i, false)))) ↔
        LinearIndependent ℚ (fun i => a (e (i, false))) :=
    L.linearIndependent_iff_of_injOn hL.injOn
  simp only [SignedPairs, Function.comp_apply, he, ← map_neg, ← map_zero L, hL.eq_iff]

/-- A single rational matrix preserves the column dimension, both laws
and the pairing condition, including when b lies outside the span. -/
theorem exists_walk_coordinates (a : I → V) (b : V) :
    ∃ (m : ℕ) (A : Matrix (Fin m) I ℚ) (z : Fin m → ℚ),
      A.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range a)) ∧
      signMass A z = vectorSignMass a b ∧
      (∀ q : ℝ, lazyMass q A = vectorLazyMass q a) ∧
      (z = 0 ↔ b = 0) ∧ (Paired A ↔ SignedPairs ℚ a) := by
  let H := Submodule.span ℚ (insert b (Set.range a))
  have : FiniteDimensional ℚ H :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_range a).insert b)
  let m := Module.finrank ℚ H
  let E : H ≃ₗ[ℚ] (Fin m → ℚ) := (Module.finBasis ℚ H).equivFun
  let L : (Fin m → ℚ) →ₗ[ℚ] V := H.subtype.comp E.symm.toLinearMap
  have hL : Function.Injective L := H.subtype_injective.comp E.symm.injective
  let c (i : I) : H := ⟨a i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  let t : H := ⟨b, Submodule.subset_span (Set.mem_insert _ _)⟩
  let A : Matrix (Fin m) I ℚ := Matrix.of fun j i => E (c i) j
  let z := E t
  have hc (i : I) : L (A.col i) = a i := by
    change (E.symm (E (c i)) : H).val = a i
    rw [E.symm_apply_apply]
  have hz : L z = b := by
    change (E.symm (E t) : H).val = b
    rw [E.symm_apply_apply]
  have he (x : I → ℤ) : L (A *ᵥ (fun i => (x i : ℚ))) = ∑ i, x i • a i := by
    rw [mulVec_intCast_eq_sum, map_sum]
    simp only [map_zsmul, hc]
  refine ⟨m, A, z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← A.finrank_span_range_col, (Submodule.equivMapOfInjective L hL _).finrank_eq,
      Submodule.map_span, ← Set.range_comp, show L ∘ A.col = a from funext hc]
  · rw [signMass, vectorSignMass]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← hL.eq_iff, he (fun i => sign (x i)), hz]
  · intro q
    refine sum_congr rfl fun y _ => ?_
    rw [← hL.eq_iff, he (fun i => jump (y i)), map_zero]
  · rw [← hL.eq_iff, hz, map_zero]
  · rw [paired_iff_signedPairs, ← signedPairs_map L hL A.col,
      show L ∘ A.col = a from funext hc]

/-- The sharp comparison with the dimension of the rational column span.
The ambient space may have arbitrary dimension. -/
theorem vector_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range a)) *
      vectorSignMass a b ≤ vectorLazyMass p a := by
  obtain ⟨_, A, z, hr, hs, hl, _⟩ := exists_walk_coordinates a b
  rw [← hs, ← hl, ← hr]
  exact comparison hp hle A z

/-- At a positive parameter equality detects the zero target and an
independent signed pairing over the rationals. -/
theorem vector_comparison_eq_iff (hp : 0 < p) (hle : p ≤ 1 / 32) (a : I → V) (b : V) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range a)) *
      vectorSignMass a b = vectorLazyMass p a ↔ b = 0 ∧ SignedPairs ℚ a := by
  obtain ⟨_, A, z, hr, hs, hl, hz, hpair⟩ := exists_walk_coordinates a b
  rw [← hs, ← hl, ← hr, comparison_eq_iff hp hle, hz, hpair]

end LazyWalk.Exact
