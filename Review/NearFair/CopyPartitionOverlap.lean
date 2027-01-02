module

public import Review.NearFair.CopyPartitionCount
public import Review.NearFair.CopyPartitionMass
public import Review.NearFair.RelationIntersections

@[expose] public section

/-!
# Actual overlap bounds for every fixed corank

Distinct canonical level-k labels impose at least k+1 independent scalar
relations. Opposite-side labels determine exactly 2kn-k² matrix entries.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def joinCopyRelations {n : ℕ} (l l' : CopyPartition n) :
    Matrix ({i // i ∈ copyDependent l} ⊕ {i // i ∈ copyDependent l'}) (Fin n) ℝ :=
  Sum.elim (copyPartitionRelation l) (copyPartitionRelation l')

theorem rank_joinCopyRelations_ge {n k : ℕ} (l l' : CopyLevelLabel n k) (hne : l ≠ l') :
    k + 1 ≤ (joinCopyRelations l.val l'.val).rank := by
  have hrange : Set.range (joinCopyRelations l.val l'.val).row =
      Set.range (copyPartitionRelation l.val) ∪ Set.range (copyPartitionRelation l'.val) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hdim : (joinCopyRelations l.val l'.val).rank =
      Module.finrank ℝ (copyPartitionSpace l.val ⊔ copyPartitionSpace l'.val : Submodule ℝ (Fin n → ℝ)) := by
    rw [← Matrix.finrank_span_range_row, hrange, Submodule.span_union]
    rfl
  have hdl : Module.finrank ℝ (copyPartitionSpace l.val) = k :=
    (copyPartitionSpace_finrank l.val).trans l.property
  have hdl' : Module.finrank ℝ (copyPartitionSpace l'.val) = k :=
    (copyPartitionSpace_finrank l'.val).trans l'.property
  by_contra hlt
  have hb : Module.finrank ℝ
      (copyPartitionSpace l.val ⊔ copyPartitionSpace l'.val : Submodule ℝ (Fin n → ℝ)) ≤ k := by omega
  have he : copyPartitionSpace l.val = copyPartitionSpace l.val ⊔ copyPartitionSpace l'.val :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (hb.trans_eq hdl.symm)
  have he' : copyPartitionSpace l'.val = copyPartitionSpace l.val ⊔ copyPartitionSpace l'.val :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (hb.trans_eq hdl'.symm)
  exact hne (Subtype.ext (copyPartitionSpace_injective (he.trans he'.symm)))

theorem copyLevelPattern_inter_le {n k : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : CopyLevelLabel n k) (hne : l ≠ l') :
    columnMass p (fun x => copyPartitionPattern l.val x ∧ copyPartitionPattern l'.val x) ≤
      h ^ (k + 1) := by
  have himp (x : Fin n → Bool) (hx : copyPartitionPattern l.val x ∧ copyPartitionPattern l'.val x) :
      joinCopyRelations l.val l'.val *ᵥ (fun i => if x i then (1 : ℝ) else -1) = 0 := by
    funext i
    cases i with
    | inl i => exact copyPartitionPattern_relation l.val x hx.1 i
    | inr i => exact copyPartitionPattern_relation l'.val x hx.2 i
  apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg himp).trans
  exact (sign_affine_mass_le_rank hp0 hp1 hh hp hpc (joinCopyRelations l.val l'.val) 0).trans
    (pow_le_pow_of_le_one hh hh1 (rank_joinCopyRelations_ge l l' hne))

theorem copyPartition_mass_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l : CopyPartition n) : columnMass p (copyPartitionPattern l) ≤ h ^ copyDefect l := by
  let : Fintype {i // i ∈ copyDependent l} := Subtype.fintype _
  have hc : Fintype.card {i // i ∈ copyDependent l} = copyDefect l := by
    simp only [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter, copyDefect]
  rw [← hc]
  exact columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc (fun i => i ∈ copyDependent l)
    (copyPartitionPattern l) (copyPartitionPattern_unique l)

theorem card_cross_deleted_general {n k : ℕ} (D E : Finset (Fin n))
    (hD : D.card = k) (hE : E.card = k) :
    Fintype.card {z : Fin n × Fin n // z.1 ∈ D ∨ z.2 ∈ E} = 2 * k * n - k * k := by
  let U := (D.product univ) ∪ (univ.product E)
  have hinter : (D.product (univ : Finset (Fin n))) ∩ (univ.product E) = D.product E := by
    ext z
    simp only [Finset.product_eq_sprod, mem_inter, mem_product, mem_univ, and_true, true_and]
  have hc := card_union_add_card_inter (D.product (univ : Finset (Fin n))) (univ.product E)
  rw [hinter] at hc
  simp only [Finset.product_eq_sprod, card_product, hD, hE, card_univ, Fintype.card_fin] at hc
  have hfilter : ((univ : Finset (Fin n × Fin n)).filter (fun z => z.1 ∈ D ∨ z.2 ∈ E)) = U := by
    ext z
    simp [U, Finset.product_eq_sprod]
  rw [Fintype.card_subtype, hfilter]
  change U.card = _
  change U.card + k * k = k * n + n * k at hc
  have he : k * n + n * k = 2 * k * n := by ring
  rw [he] at hc
  omega

theorem prob_copyLevelCross_le {n k : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : CopyLevelLabel n k) :
    prob (bernMat p (Fin n) (Fin n)) (fun M =>
      columnEvent (copyPartitionPattern l.val) M ∧
      columnEvent (copyPartitionPattern l'.val) (fun i j => M j i)) ≤ h ^ (2 * k * n - k * k) := by
  rw [← prob_bernVec_curry]
  have hc := card_cross_deleted_general (copyDependent l.val) (copyDependent l'.val)
    l.property l'.property
  rw [← hc]
  apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc
    (fun z : Fin n × Fin n => z.1 ∈ copyDependent l.val ∨ z.2 ∈ copyDependent l'.val)
  intro x y hx hy hkeep
  have hrows (i : Fin n) (hi : i ∉ copyDependent l.val) :
      (fun j => x (i, j)) = (fun j => y (i, j)) := by
    apply copyPartitionPattern_unique l'.val _ _ (hx.2 i) (hy.2 i)
    intro j hj
    exact hkeep (i, j) (by simp [hi, hj])
  have hcols (j : Fin n) : (fun i => x (i, j)) = (fun i => y (i, j)) := by
    apply copyPartitionPattern_unique l.val _ _ (hx.1 j) (hy.1 j)
    exact fun i hi => congrFun (hrows i hi) j
  funext z
  exact congrFun (hcols z.2) z.1

end

end NearFair
