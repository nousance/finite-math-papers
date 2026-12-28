module

public import FiniteMath.FiniteLaw.JSSSparseMass

@[expose] public section

/-!
# Passing from pivot implications to a product-law mass bound

This finite identity allows zero weights in the ambient alphabet. The
pivot graph is an upper bound even when the subspace has more relations
than the selected pivots. No equality of subspaces is assumed.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

variable {J B : Type} [Fintype J] [DecidableEq J] [Fintype B]

theorem pivot_mass_le_graph (μ : B → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (p : J → Prop) [DecidablePred p]
    (L : ({j // ¬p j} → B) → ({j // p j} → B))
    (E : (J → B) → Prop)
    (hE : ∀ x, E x → ∀ j : {j // p j}, x j = L (fun i => x i) j) :
    (∑ x : J → B, if E x then JSS.maskMass μ x else 0) ≤
      ∑ x : {j // ¬p j} → B, JSS.maskMass μ x * ∏ i : {j // p j}, μ (L x i) := by
  let G : ({j // ¬p j} → B) × ({j // p j} → B) → ℝ := fun z =>
    if ∀ j, z.2 j = L z.1 j then JSS.maskMass μ z.1 * JSS.maskMass μ z.2 else 0
  have hG : (∑ z, G z) =
      ∑ x : {j // ¬p j} → B, JSS.maskMass μ x * ∏ i : {j // p j}, μ (L x i) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    change (∑ y : {j // p j} → B, if ∀ j, y j = L x j then
      JSS.maskMass μ x * JSS.maskMass μ y else 0) = _
    simp only [← funext_iff]
    simp [JSS.maskMass]
  let e := (Equiv.piEquivPiSubtypeProd p (fun _ => B)).trans (Equiv.prodComm _ _)
  rw [← hG, ← e.sum_comp G]
  apply sum_le_sum
  intro x _
  have hmass : JSS.maskMass μ (e x).1 * JSS.maskMass μ (e x).2 = JSS.maskMass μ x := by
    rw [mul_comm]
    exact Fintype.prod_subtype_mul_prod_subtype p (fun j => μ (x j))
  unfold G
  rw [hmass]
  split
  · rename_i hx
    exact le_of_eq (ite_eq_left (hE x hx)).symm
  · split
    · exact JSS.maskMass_nonneg hμ x
    · exact le_rfl

/-- The distribution of the residue vector is exactly the product of the
single-symbol pushforwards. This identity permits unused field elements. -/
theorem mask_pushforward {ι : Type} [Fintype ι]
    (w : ι → ℝ) (a : ι → B) (f : (J → B) → ℝ) :
    (∑ y : J → B, JSS.maskMass (fun b => ∑ i, if a i = b then w i else 0) y * f y) =
      ∑ x : J → ι, JSS.maskMass w x * f (a ∘ x) := by
  have hp (y : J → B) :
      JSS.maskMass (fun b => ∑ i, if a i = b then w i else 0) y =
        ∑ x : J → ι, if a ∘ x = y then JSS.maskMass w x else 0 := by
    unfold JSS.maskMass
    rw [prod_univ_sum (fun _ : J => (univ : Finset ι))
      (fun j i => if a i = y j then w i else 0), Fintype.piFinset_univ]
    apply sum_congr rfl
    intro x _
    simp [prod_ite_zero, Function.comp_def, funext_iff]
  simp_rw [hp, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

end JSS.Extremizer
