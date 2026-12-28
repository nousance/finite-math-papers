module

public import Review.ExpansionProof.PrescribedSpan
public import Review.ExpansionProof.LawHead

@[expose] public section

/-! # Fresh tests with centers determined by the prescribed strip -/

noncomputable section
namespace FiniteMath.Boundary.Prescribed

open Finset Module FiniteMath.Review
open scoped Classical Matrix

variable {p q m l k t s : ℕ} {ρ δ d : ℝ}

/-- The output target consists of combinations of the fixed top rows
restricted to the retained random columns. No norm bound is needed on F. -/
def topMap (F : Block p l) : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) where
  toFun u := WithLp.toLp 2 (u ᵥ* F)
  map_add' u v := by rw [Matrix.add_vecMul]; rfl
  map_smul' a u := by rw [Matrix.smul_vecMul]; rfl

theorem topMap_finrank (F : Block p l) : finrank ℝ (LinearMap.range (topMap F)) ≤ p := by
  simpa only [finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_le (topMap F)

/-- The equation forced by a left relation in a single random column. -/
theorem form_eq {C : Block p q} {F : Block p l} {G : Block m q} {x : Sample m l}
    {u : Fin p ⊕ Fin m → ℝ} (hu : u ᵥ* array C F G x = 0) (j : Fin l) :
    HeadLaw.form (u ∘ Sum.inr) (x j) = -((u ∘ Sum.inl ᵥ* F) j) := by
  rw [array, Matrix.vecMul_fromBlocks] at hu
  have h := congrFun hu (.inr j)
  change (u ∘ Sum.inl ᵥ* F) j + (u ∘ Sum.inr ᵥ* realMat x) j = 0 at h
  rw [← eq_neg_of_add_eq_zero_right h]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Normalize only the projected coefficients. Both their support and
their all-center atom bound are invariant under nonzero scaling. -/
theorem projected_atom_le {C : Block p q} {F : Block p l} {G : Block m q} {x : Sample m l}
    {u : Fin p ⊕ Fin m → ℝ} (hu : u ᵥ* array C F G x = 0)
    (hs : s < twoSupport (u ∘ Sum.inr))
    (hgood : ¬twoProjected ρ δ d s (LinearMap.range (topMap F)) x) (z : ℝ) :
    ExpansionInput.freshAtom ρ δ (u ∘ Sum.inr) z ≤ d := by
  obtain ⟨a, ha, hunit⟩ := HeadLaw.unit_scale _ ((Nat.zero_le s).trans_lt hs)
  by_contra! hz
  apply hgood
  refine ⟨a • (u ∘ Sum.inr), hunit, ?_, ?_, a*z, ?_⟩
  · rwa [HeadLaw.support_smul ha]
  · change HeadLaw.rowMap x _ ∈ _
    rw [map_smul]
    apply Submodule.smul_mem
    refine ⟨-(u ∘ Sum.inl), ?_⟩
    ext j
    change ((-(u ∘ Sum.inl)) ᵥ* F) j = HeadLaw.form (u ∘ Sum.inr) (x j)
    rw [Matrix.neg_vecMul, Pi.neg_apply, form_eq hu]
  · rwa [HeadLaw.atom_smul ha]

/-- The omitted columns must pass the equation for every left relation
of the retained block. The right-hand side may vary across the tests. -/
def tests (C : Block p q) (F : Block p l) (G : Block m q) (D : Block p k)
    (x : Sample m l) (y : Sample m k) : Prop :=
  ∀ u, u ᵥ* array C F G x = 0 →
    ∀ j, HeadLaw.form (u ∘ Sum.inr) (y j) = -((u ∘ Sum.inl ᵥ* D) j)

theorem tests_of_spans {C : Block p q} {F : Block p l} {G : Block m q}
    {x : Sample m l} {r : Fin k → Fin l} {v : ℕ} (c : Fin v → Fin l)
    (hspan : spans (array C F G x) r) :
    tests C (F.submatrix id r) G (F.submatrix id c) (subSample id r x) (subSample id c x) := by
  intro u hu j
  rw [← array_cols] at hu
  exact form_eq (hspan.persist hu) (c j)

/-- Use one nonzero relation chosen on the retained block. The projected
exclusion makes its random part long. Independence supplies the product of
all the individual bounds, including the empty product for k = 0. -/
theorem tests_le (ht : t < p+m) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    {C : Block p q} {F : Block p l} {G : Block m q} (D : Block p k)
    {x : Sample m l} (hx : event t s C F G x)
    (hgood : ¬twoProjected ρ δ d s (LinearMap.range (topMap F)) x) :
    prob ρ (pos ρ δ) (neg ρ δ) (tests C F G D x) ≤ d^k := by
  obtain ⟨u, hu, hne⟩ := exists_relation hx.1 ht
  have hs := hx.2.1 u hu hne
  let P (j : Fin k) (y : Word m) := HeadLaw.form (u ∘ Sum.inr) y = -((u ∘ Sum.inl ᵥ* D) j)
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hn (F := fun y => ∀ j, P j (y j)) (fun _ h => h u hu)).trans ?_
  rw [prob_forall_col P]
  have he : (∏ _ : Fin k, d) = d^k := by rw [prod_const, card_univ, Fintype.card_fin]
  refine le_trans ?_ he.le
  refine prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => ?_) (fun j _ => ?_)
  · split
    · exact colMass_nonneg hρ hp hn _
    · exact le_rfl
  · have h := projected_atom_le hu hs hgood (-((u ∘ Sum.inl ᵥ* D) j))
    rw [← Input_atom] at h
    exact h

end FiniteMath.Boundary.Prescribed
end
