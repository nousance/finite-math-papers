module

public import Review.LawEveryProof.Base
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Lemma 16.4: the mass of an affine subspace

As in the paper, a set of coordinates determines the points of the subspace, and each other coordinate costs a factor
`p`. The coordinates are chosen so that their functionals are independent on the direction and span the others.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- At most `dim W` coordinates determine the elements of `W`. -/
theorem exists_determining (W : Submodule F (J → F)) :
    ∃ C : Finset J, C.card ≤ Module.finrank F W ∧ ∀ v ∈ W, (∀ j ∈ C, v j = 0) → v = 0 := by
  let f : J → Module.Dual F W := fun j => (LinearMap.proj j).comp W.subtype
  obtain ⟨K, u, hu, hsp, hli⟩ := exists_linearIndependent' F f
  let _ : Fintype K := Fintype.ofInjective u hu
  refine ⟨univ.image u, ?_, fun v hv h => funext fun j => ?_⟩
  · refine card_image_le.trans ?_
    have h := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at h
  · let N : Submodule F (Module.Dual F W) := LinearMap.ker (Module.Dual.eval F W ⟨v, hv⟩)
    have h1 : Submodule.span F (Set.range (f ∘ u)) ≤ N := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      exact h (u k) (mem_image_of_mem u (mem_univ k))
    have h2 : f j ∈ N := h1 (hsp ▸ Submodule.subset_span ⟨j, rfl⟩)
    exact h2

theorem largest_le_one (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1) : largest w ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp at hs
  · obtain ⟨s, h⟩ := exists_largest w
    rw [← h, ← hs]
    exact single_le_sum (f := w) (fun s _ => hw s) (mem_univ s)

omit [Fintype ι] in
theorem largest_nonneg (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) : 0 ≤ largest w := Real.iSup_nonneg hw

/-- The form that covers linear and affine subspaces: the differences of the words of an event lie in `W`. -/
theorem rowMass_le_of_sub (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hs : ∑ s, w s = 1) (W : Submodule F (J → F)) (E : (J → ι) → Prop)
    (hE : ∀ x y, E x → E y → (fun j => a (x j) - a (y j)) ∈ W) :
    rowMass w E ≤ largest w ^ (Fintype.card J - Module.finrank F W) := by
  obtain ⟨C, hC, hd⟩ := exists_determining W
  have hl := largest_nonneg w hw
  have hinj : Set.InjOn (fun (x : J → ι) (j : C) => x j) (univ.filter E : Finset (J → ι)) := by
    intro x hx y hy hxy
    have hx' : E x := (mem_filter.1 hx).2
    have hy' : E y := (mem_filter.1 hy).2
    have h := hd _ (hE x y hx' hy') fun j hj => by
      rw [show x j = y j from congrFun hxy ⟨j, hj⟩, sub_self]
    exact funext fun j => ha (sub_eq_zero.1 (congrFun h j))
  have h1 : ∑ x ∈ univ.filter E, ∏ j ∈ C, w (x j) ≤ 1 := by
    rw [← rowMass_true (J := C) w hs]
    unfold rowMass
    simp only [ite_true]
    have h2 : ∀ x ∈ univ.filter E, ∏ j ∈ C, w (x j) = ∏ j : C, w (x j) := fun x _ =>
      (prod_coe_sort C fun j => w (x j)).symm
    rw [sum_congr rfl h2, ← sum_image (g := fun (x : J → ι) (j : C) => x j) (f := fun y : C → ι => ∏ j, w (y j)) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => hw _
  calc rowMass w E = ∑ x ∈ univ.filter E, ∏ j, w (x j) := (sum_filter _ _).symm
    _ ≤ ∑ x ∈ univ.filter E, (∏ j ∈ C, w (x j)) * largest w ^ Cᶜ.card := by
        refine sum_le_sum fun x _ => ?_
        rw [← prod_mul_prod_compl C]
        exact mul_le_mul_of_nonneg_left ((prod_le_prod₀ (fun _ _ => hw _) fun j _ => le_largest w _).trans_eq
          (prod_const _)) (prod_nonneg fun _ _ => hw _)
    _ ≤ largest w ^ Cᶜ.card := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (pow_nonneg hl _) h1
    _ ≤ _ := pow_le_pow_of_le_one hl (largest_le_one w hw hs) (by rw [card_compl]; omega)

/-- A linear subspace of dimension at most `d`. -/
theorem rowMass_subspace_le (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hs : ∑ s, w s = 1) (W : Submodule F (J → F)) (d : ℕ) (hd : Module.finrank F W ≤ d) :
    rowMass w (fun x : J → ι => (fun j => a (x j)) ∈ W) ≤ largest w ^ (Fintype.card J - d) :=
  (rowMass_le_of_sub a ha w hw hs W _ fun _ _ hx hy => W.sub_mem hx hy).trans
    (pow_le_pow_of_le_one (largest_nonneg w hw) (largest_le_one w hw hs) (by omega))

/-- Lemma 16.4. The hypothesis that the subspace is not empty is not needed. -/
theorem affine_mass (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hs : ∑ s, w s = 1) (t : ℕ) (V : AffineSubspace F (Fin t → F)) :
    (∑ x : Fin t → ι, if (fun i => a (x i)) ∈ V then ∏ i, w (x i) else 0) ≤
      largest w ^ (t - Module.finrank F V.direction) := by
  have h := rowMass_le_of_sub a ha w hw hs V.direction (fun x : Fin t → ι => (fun i => a (x i)) ∈ V)
    fun x y hx hy => V.vsub_mem_direction hx hy
  rwa [Fintype.card_fin] at h

end FiniteMath.LawEvery
