module

public import Review.MarginEntropyProof.Pivot

@[expose] public section

/-! # Rank gains of a corner are nonnegative

Paper 8, Section 11.3: the mixed difference γ of the ranks on a grid cell. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

variable {F : Type*} [Field F] {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

lemma finrank_super {V V' : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] (π : V →ₗ[F] V') {W U : Submodule F V} (h : W ≤ U) :
    Module.finrank F W + Module.finrank F (U.map π) ≤ Module.finrank F U + Module.finrank F (W.map π) := by
  have key : ∀ S : Submodule F V, Module.finrank F (S.map π) + Module.finrank F (S ⊓ LinearMap.ker π : Submodule F V) =
      Module.finrank F S := by
    intro S
    have := (π.domRestrict S).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at this
    rw [← this]; congr 1
    have e : (S ⊓ LinearMap.ker π) = ((LinearMap.ker π).comap S.subtype).map S.subtype := by
      rw [Submodule.map_comap_subtype]
    rw [e]
    exact Submodule.finrank_map_subtype_eq _ _
  have a := key W
  have c := key U
  have : Module.finrank F (W ⊓ LinearMap.ker π : Submodule F V) ≤ Module.finrank F (U ⊓ LinearMap.ker π : Submodule F V) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  omega

/-- Zero the columns outside Y. -/
def colProj (F : Type*) [Field F] (Y : Finset N) : (N → F) →ₗ[F] (N → F) where
  toFun f := fun j => if j ∈ Y then f j else 0
  map_add' f g := by funext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' a f := by funext j; simp

def rect (X : Finset M) (Y : Finset N) (A : Matrix M N F) : Matrix M N F :=
  Matrix.of fun i j => if i ∈ X ∧ j ∈ Y then A i j else 0

omit [Fintype M] [Fintype N] in
lemma span_rect (X : Finset M) (Y : Finset N) (A : Matrix M N F) :
    Submodule.span F (Set.range (rect X Y A).row) =
      (Submodule.span F (Set.range (rowPart X A).row)).map (colProj F Y) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i j
  simp only [rect, rowPart, Matrix.row, colProj, Function.comp, of_apply, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : i ∈ X <;> by_cases h2 : j ∈ Y <;> simp [h1, h2]

/-- The rank is supermodular on nested rectangles. -/
theorem rank_super {X X' : Finset M} {Y Y' : Finset N} (hX : X ⊆ X') (hY : Y ⊆ Y') (A : Matrix M N F) :
    (rect X Y' A).rank + (rect X' Y A).rank ≤ (rect X' Y' A).rank + (rect X Y A).rank := by
  have e : ∀ X : Finset M, rect X Y A = rect X Y (rect X' Y' A) ∨ ¬ X ⊆ X' := by
    intro Z
    by_cases h : Z ⊆ X'
    · left; ext i j; simp only [rect, of_apply]
      by_cases h1 : i ∈ Z ∧ j ∈ Y
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left ⟨h h1.1, hY h1.2⟩]
      · rw [ite_eq_right h1, ite_eq_right h1]
    · right; exact h
  have e1 : rowPart X (rect X' Y' A) = rect X Y' A := by
    ext i j; simp only [rect, rowPart, of_apply]
    by_cases h1 : i ∈ X <;> by_cases h2 : j ∈ Y' <;> simp [h1, h2, hX _]
  have e2 : rowPart X' (rect X' Y' A) = rect X' Y' A := by
    ext i j; simp only [rect, rowPart, of_apply]
    by_cases h1 : i ∈ X' <;> simp [h1]
  have W : Submodule.span F (Set.range (rect X Y' A).row) ≤ Submodule.span F (Set.range (rect X' Y' A).row) := by
    rw [← e1, span_rowPart, Submodule.span_le]
    rintro _ ⟨i, -, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
  have H := finrank_super (colProj F Y) W
  have f1 := span_rect X Y (rect X' Y' A)
  have f2 := span_rect X' Y (rect X' Y' A)
  rw [e1, ← (e X).resolve_right (not_not.2 hX)] at f1
  rw [e2, ← (e X').resolve_right (not_not.2 subset_rfl)] at f2
  rw [← f1, ← f2] at H
  simpa only [finrank_span_range_row] using H

end MarginEntropy
