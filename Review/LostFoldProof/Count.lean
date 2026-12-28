module

public import Review.LostFoldProof.Fold
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Complex.Basic

@[expose] public section

/-!
# Lemma A.5: the folding map in the paper's words
-/

noncomputable section
open Finset LostOrbits
open scoped Classical Topology Matrix
namespace FiniteMath.LostFold

variable {r k : ℕ}

/-- The product of the forms h j - 1 is the product of the h j and terms of lower degree. -/
theorem top_part (c : Fin k → Fin r → ℝ) (s : Finset (Fin k)) : ∃ q : MvPolynomial (Fin r) ℝ,
    ∏ j ∈ s, aff (c j) = ∏ j ∈ s, (∑ b, MvPolynomial.C (c j b) * MvPolynomial.X b) + q ∧
      (q = 0 ∨ q.totalDegree < s.card) := by
  have lin (j : Fin k) : (∑ b, MvPolynomial.C (c j b) * MvPolynomial.X b :
      MvPolynomial (Fin r) ℝ).totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun b _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, .inl rfl⟩
  | insert a s ha ih =>
    obtain ⟨q, e, hq⟩ := ih
    refine ⟨aff (c a) * q - ∏ j ∈ s, (∑ b, MvPolynomial.C (c j b) * MvPolynomial.X b), ?_, ?_⟩
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, e, aff]; ring
    · right
      rw [Finset.card_insert_of_notMem ha]
      refine Nat.lt_succ_iff.mpr ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_))
      · rcases hq with rfl | hq
        · simp
        · have h1 := MvPolynomial.totalDegree_mul (aff (c a)) q
          have h2 := aff_degree (c a)
          omega
      · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        exact (Finset.sum_le_sum fun j _ => lin j).trans (by simp)

theorem leading (c : Fin r → Fin k → Fin r → ℝ) (i : Fin r) :
    MvPolynomial.homogeneousComponent k (lists c i).prod =
      ∏ j, ∑ b, MvPolynomial.C (c i j b) * MvPolynomial.X b := by
  obtain ⟨q, e, hq⟩ := top_part (c i) univ
  rw [lists, List.prod_ofFn, e, map_add]
  have h1 : MvPolynomial.homogeneousComponent k q = 0 := by
    rcases hq with rfl | hq
    · exact map_zero _
    · exact MvPolynomial.homogeneousComponent_eq_zero k q (by simpa using hq)
  have h2 : (∏ j, ∑ b, MvPolynomial.C (c i j b) * MvPolynomial.X b :
      MvPolynomial (Fin r) ℝ).IsHomogeneous k := by
    have := MvPolynomial.IsHomogeneous.prod (univ : Finset (Fin k))
      (fun j => (∑ b, MvPolynomial.C (c i j b) * MvPolynomial.X b : MvPolynomial (Fin r) ℝ))
      (fun _ => 1) fun j _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => by
        simpa using (MvPolynomial.isHomogeneous_C (Fin r) (c i j b)).mul (MvPolynomial.isHomogeneous_X ℝ b)
    simpa using this
  rw [h1, add_zero, MvPolynomial.homogeneousComponent_of_mem h2, if_pos rfl]

variable {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}

theorem folding [Finite G] (hr : 1 ≤ r) (h0 : (0 : Fin r → ℝ) ∈ interior Ω) :
    ∃ F : Fin r → MvPolynomial (Fin r) ℝ, (∀ i, isInvariant G (F i)) ∧
      (∀ i, (F i).totalDegree = Nat.card G) ∧
      (∀ x : Fin r → ℂ, (∀ i, MvPolynomial.aeval x
        (MvPolynomial.homogeneousComponent (Nat.card G) (F i)) = 0) → x = 0) ∧
      ∃ U : Set (Fin r → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
        {x : Fin r → ℂ | ∀ i, MvPolynomial.aeval x (F i) = (y i : ℂ)}.ncard = Nat.card G ^ r ∧
        ∀ x : Fin r → ℂ, (∀ i, MvPolynomial.aeval x (F i) = (y i : ℂ)) →
          ∃ z : Fin r → ℝ, (∀ i, x i = z i) ∧ z ∈ interior Ω ∧ ∀ g ∈ G, g z = z → g = 1 := by
  obtain ⟨c, dc, inv, U, oU, nU, H⟩ := fold (G := G) h0
  let k := Nat.card G
  have k0 : 0 < k := Nat.card_pos
  let C (i : Fin r) (j : Fin k) (b : Fin r) : ℂ := (c i j b : ℂ)
  have dC (σ : Fin r → Fin k) : (Matrix.det fun i => C i (σ i)) ≠ 0 := by
    have : (Matrix.det fun i => C i (σ i)) = ((Matrix.det fun i => c i (σ i) : ℝ) : ℂ) := by
      have := RingHom.map_det Complex.ofRealHom (fun i => c i (σ i) : Mat r)
      exact this.symm
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (dc σ)
  have good := good_lists k0 C dC
  have eC (i) (x : Fin r → ℂ) : MvPolynomial.aeval x (lists c i).prod =
      MvPolynomial.eval x (lists C i).prod := by
    rw [lists_prod, lists, List.prod_ofFn, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [aff, C, dotProduct]
  have lead (x : Fin r → ℂ) (i) : MvPolynomial.aeval x
      (MvPolynomial.homogeneousComponent k (lists c i).prod) = ∏ j, C i j ⬝ᵥ x := by
    rw [leading, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [C, dotProduct]
  refine ⟨fun i => (lists c i).prod, inv, fun i => le_antisymm ?_ ?_, fun x hx => ?_, U, oU, nU,
    fun y hy => ?_⟩
  · change (lists c i).prod.totalDegree ≤ k
    rw [lists, List.prod_ofFn]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    exact (Finset.sum_le_sum fun j _ => aff_degree _).trans (by simp [k])
  · by_contra lt
    have z := MvPolynomial.homogeneousComponent_eq_zero k (lists c i).prod (not_le.mp lt)
    rw [leading, Finset.prod_eq_zero_iff] at z
    obtain ⟨j, _, hj⟩ := z
    refine dc (fun _ => j) (Matrix.det_eq_zero_of_row_eq_zero i fun b => ?_)
    have := congrArg (MvPolynomial.eval (Pi.single b (1:ℝ))) hj
    simpa [Pi.single_apply] using this
  · choose σ _ hσ using fun i => Finset.prod_eq_zero_iff.mp ((lead x i).symm.trans (hx i))
    by_contra x0
    exact dC σ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, x0, funext hσ⟩)
  · obtain ⟨z, iz, ez, inz, free, _⟩ := H y hy
    let Z (σ : Fin r → Fin k) : Fin r → ℂ := fun b => (z σ b : ℂ)
    have iZ : Function.Injective Z := fun σ τ h => iz (funext fun b =>
      Complex.ofReal_injective (congrFun h b))
    have eZ (σ i) : MvPolynomial.aeval (Z σ) (lists c i).prod = (y i : ℂ) := by
      rw [eC, lists_prod, ← ez σ i, lists_prod, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [C, Z, dotProduct]
    have all (x : Fin r → ℂ) (hx : ∀ i, MvPolynomial.aeval x (lists c i).prod = (y i : ℂ)) :
        ∃ σ, x = Z σ := by
      by_contra! no
      have := fibre_card good (ι := Option (Fin r → Fin k)) (x := fun o => o.elim x Z)
        (y := fun i => (y i : ℂ)) (by
          rintro (_ | σ) (_ | τ) h
          · rfl
          · exact absurd h (no τ)
          · exact absurd h.symm (no σ)
          · exact congrArg some (iZ h)) (by
          rintro (_ | σ) i
          · exact (eC i x).symm.trans (hx i)
          · exact (eC i (Z σ)).symm.trans (eZ σ i))
      simp at this
    refine ⟨?_, fun x hx => ?_⟩
    · have : {x : Fin r → ℂ | ∀ i, MvPolynomial.aeval x (lists c i).prod = (y i : ℂ)} =
          Set.range Z := by
        ext x
        exact ⟨fun h => (all x h).imp fun _ h => h.symm, by rintro ⟨σ, rfl⟩ i; exact eZ σ i⟩
      rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ iZ, Set.ncard_univ,
        Nat.card_eq_fintype_card]
      simp [k]
    · obtain ⟨σ, rfl⟩ := all x hx
      exact ⟨z σ, fun _ => rfl, inz σ, free σ⟩

end FiniteMath.LostFold
