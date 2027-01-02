module

public import Review.NearFair.ThetaRank
public import Review.NearFair.CopySpaces

@[expose] public section

/-!
# The theta relation space and its sparsity invariant

Every nonzero theta relation has at least four active coordinates. In
particular theta labels cannot coincide with elementary or copy-circuit
spaces, all of which contain a nonzero two-sparse vector.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def thetaEmbedding {n : ℕ} (l : ThetaLabel n) : Fin 6 ↪ Fin n :=
  (matchingEmbedding l.2.1).trans (selectedRows l.1)

def thetaSigns {n : ℕ} (l : ThetaLabel n) (i : Fin 6) : Bool :=
  Fin.cons (α := fun _ : Fin 6 => Bool) false l.2.2 (matchingEmbedding l.2.1 i)

def thetaU {n : ℕ} (l : ThetaLabel n) : Fin n → ℝ :=
  embeddedRelation (thetaEmbedding l) (thetaCoefficients₁ (fun i => copySign (thetaSigns l i)))

def thetaV {n : ℕ} (l : ThetaLabel n) : Fin n → ℝ :=
  embeddedRelation (thetaEmbedding l) (thetaCoefficients₂ (fun i => copySign (thetaSigns l i)))

def thetaRelations {n : ℕ} (l : ThetaLabel n) : Fin 2 → Fin n → ℝ := ![thetaU l, thetaV l]

def thetaSpace {n : ℕ} (l : ThetaLabel n) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ({thetaU l, thetaV l} : Set (Fin n → ℝ))

theorem thetaU_apply {n : ℕ} (l : ThetaLabel n) (i : Fin 6) :
    thetaU l (thetaEmbedding l i) = thetaCoefficients₁ (fun j => copySign (thetaSigns l j)) i :=
  embeddedRelation_apply _ _ _

theorem thetaV_apply {n : ℕ} (l : ThetaLabel n) (i : Fin 6) :
    thetaV l (thetaEmbedding l i) = thetaCoefficients₂ (fun j => copySign (thetaSigns l j)) i :=
  embeddedRelation_apply _ _ _

theorem thetaRelations_independent {n : ℕ} (l : ThetaLabel n) :
    LinearIndependent ℝ (thetaRelations l) := by
  apply two_relations_independent_of_pivots (thetaU l) (thetaV l)
    (thetaEmbedding l 2) (thetaEmbedding l 4)
  · rw [thetaU_apply]
    exact neg_ne_zero.mpr (copySign_ne_zero _)
  · rw [thetaV_apply]
    rfl
  · rw [thetaV_apply]
    exact neg_ne_zero.mpr (copySign_ne_zero _)

theorem thetaRelations_space {n : ℕ} (l : ThetaLabel n) :
    twoRelationSpace (thetaRelations l) = thetaSpace l := by
  unfold twoRelationSpace thetaRelations thetaSpace
  rw [Matrix.range_cons_cons_empty]

theorem thetaPattern_relations {n : ℕ} (l : ThetaLabel n)
    (x : Fin n → Bool) (hx : thetaLabelPattern l x) : relationPattern (thetaRelations l) x := by
  let M : Fin n → Unit → Bool := fun i _ => x i
  have hu : thetaU l ᵥ* signMatrixRect M = 0 := by
    rw [thetaU, embeddedRelation_vecMul]
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, signMatrixRect, M]
      using (theta_relation_sums (thetaSigns l) (fun i => x (thetaEmbedding l i)) hx).1
  have hv : thetaV l ᵥ* signMatrixRect M = 0 := by
    rw [thetaV, embeddedRelation_vecMul]
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, signMatrixRect, M]
      using (theta_relation_sums (thetaSigns l) (fun i => x (thetaEmbedding l i)) hx).2
  intro t
  fin_cases t
  · exact congrFun hu ()
  · exact congrFun hv ()

theorem realSupport_card_ge_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : w i ≠ 0) (hj : w j ≠ 0) (hk : w k ≠ 0) :
    3 ≤ (realSupport w).card := by
  have hs : ({i, j, k} : Finset ι) ⊆ realSupport w := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (mem_realSupport w _).mpr hi
    · exact (mem_realSupport w _).mpr hj
    · exact (mem_realSupport w _).mpr hk
  have hc := Finset.card_le_card hs
  simpa [hij, hik, hjk] using hc

theorem sparse_two_mem_thetaSpace_eq_zero {n : ℕ} (l : ThetaLabel n) (w : Fin n → ℝ)
    (hw : (realSupport w).card ≤ 2) (hmem : w ∈ thetaSpace l) : w = 0 := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  have hw2 : w (thetaEmbedding l 2) = -a * copySign (thetaSigns l 2) := by
    rw [← hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaU_apply, thetaV_apply]
    change a * (-copySign (thetaSigns l 2)) + b * 0 = _
    ring
  have hw3 : w (thetaEmbedding l 3) = -a * copySign (thetaSigns l 3) := by
    rw [← hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaU_apply, thetaV_apply]
    change a * (-copySign (thetaSigns l 3)) + b * 0 = _
    ring
  have hw4 : w (thetaEmbedding l 4) = -b * copySign (thetaSigns l 4) := by
    rw [← hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaU_apply, thetaV_apply]
    change a * 0 + b * (-copySign (thetaSigns l 4)) = _
    ring
  have hw0 : w (thetaEmbedding l 0) = (a + b) * copySign (thetaSigns l 0) := by
    rw [← hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaU_apply, thetaV_apply]
    change a * copySign (thetaSigns l 0) + b * copySign (thetaSigns l 0) = _
    ring
  have hw1 : w (thetaEmbedding l 1) = (a + b) * copySign (thetaSigns l 1) := by
    rw [← hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaU_apply, thetaV_apply]
    change a * copySign (thetaSigns l 1) + b * copySign (thetaSigns l 1) = _
    ring
  have ha : a = 0 := by
    by_contra ha
    by_cases hb : b = 0
    · have hge := realSupport_card_ge_three w (thetaEmbedding l 0) (thetaEmbedding l 1)
        (thetaEmbedding l 2)
        ((thetaEmbedding l).injective.ne (by decide))
        ((thetaEmbedding l).injective.ne (by decide))
        ((thetaEmbedding l).injective.ne (by decide))
        (by rw [hw0, hb, add_zero]; exact mul_ne_zero ha (copySign_ne_zero _))
        (by rw [hw1, hb, add_zero]; exact mul_ne_zero ha (copySign_ne_zero _))
        (by rw [hw2]; exact mul_ne_zero (neg_ne_zero.mpr ha) (copySign_ne_zero _))
      omega
    · have hge := realSupport_card_ge_three w (thetaEmbedding l 2) (thetaEmbedding l 3)
        (thetaEmbedding l 4)
        ((thetaEmbedding l).injective.ne (by decide))
        ((thetaEmbedding l).injective.ne (by decide))
        ((thetaEmbedding l).injective.ne (by decide))
        (by rw [hw2]; exact mul_ne_zero (neg_ne_zero.mpr ha) (copySign_ne_zero _))
        (by rw [hw3]; exact mul_ne_zero (neg_ne_zero.mpr ha) (copySign_ne_zero _))
        (by rw [hw4]; exact mul_ne_zero (neg_ne_zero.mpr hb) (copySign_ne_zero _))
      omega
  have hb : b = 0 := by
    by_contra hb
    have hge := realSupport_card_ge_three w (thetaEmbedding l 0) (thetaEmbedding l 1)
      (thetaEmbedding l 4)
      ((thetaEmbedding l).injective.ne (by decide))
      ((thetaEmbedding l).injective.ne (by decide))
      ((thetaEmbedding l).injective.ne (by decide))
      (by rw [hw0, ha, zero_add]; exact mul_ne_zero hb (copySign_ne_zero _))
      (by rw [hw1, ha, zero_add]; exact mul_ne_zero hb (copySign_ne_zero _))
      (by rw [hw4]; exact mul_ne_zero (neg_ne_zero.mpr hb) (copySign_ne_zero _))
    omega
  rw [← hab, ha, hb, zero_smul, zero_smul, add_zero]

theorem copyCircuitSpace_ne_thetaSpace {n r : ℕ}
    (l : CopyCircuitLabel n r) (t : ThetaLabel n) : copyCircuitSpace l ≠ thetaSpace t := by
  intro he
  have hm : copyCircuitU l ∈ thetaSpace t := he ▸ copyCircuitU_mem_space l
  apply copyCircuitU_ne_zero l
  apply sparse_two_mem_thetaSpace_eq_zero t _ ?_ hm
  rw [realSupport_copyCircuitU, l.1.property]

theorem copy2_space_ne_thetaSpace {n : ℕ} (l : Copy2Label n) (t : ThetaLabel n) :
    twoRelationSpace (copy2Relations l) ≠ thetaSpace t := by
  intro he
  have hm : copy2Relations l 0 ∈ thetaSpace t :=
    he ▸ Submodule.subset_span (Set.mem_range_self 0)
  exact (copy2Relations_independent l).ne_zero 0
    (sparse_two_mem_thetaSpace_eq_zero t _ (copy2Relations_sparse l 0) hm)

theorem copyCircuit_theta_inter_le {n r : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) (l : CopyCircuitLabel n r) (t : ThetaLabel n) :
    columnMass p (fun x => copyCircuitPattern l x ∧ thetaLabelPattern t x) ≤ h ^ 3 := by
  have himp (x : Fin n → Bool) (hx : copyCircuitPattern l x ∧ thetaLabelPattern t x) :=
    And.intro (copyCircuitPattern_relations l x hx.1) (thetaPattern_relations t x hx.2)
  apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg himp).trans
  apply twoRelation_inter_mass_le hp0 hp1 hh hh1 hp hpc
    (copyCircuitRelations l) (thetaRelations t)
    (copyCircuitRelations_independent l) (thetaRelations_independent t)
  rw [copyCircuitRelations_space, thetaRelations_space]
  exact copyCircuitSpace_ne_thetaSpace l t

theorem copy2_theta_inter_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) (l : Copy2Label n) (t : ThetaLabel n) :
    columnMass p (fun x => copy2Pattern l x ∧ thetaLabelPattern t x) ≤ h ^ 3 := by
  have himp (x : Fin n → Bool) (hx : copy2Pattern l x ∧ thetaLabelPattern t x) :=
    And.intro (copy2Pattern_relations l x hx.1) (thetaPattern_relations t x hx.2)
  apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg himp).trans
  apply twoRelation_inter_mass_le hp0 hp1 hh hh1 hp hpc
    (copy2Relations l) (thetaRelations t)
    (copy2Relations_independent l) (thetaRelations_independent t)
  rw [thetaRelations_space]
  exact copy2_space_ne_thetaSpace l t

end

end NearFair
