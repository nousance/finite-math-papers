module

public import Review.NearFair.CopyPartitionConditional
public import Review.NearFair.CopyPartitionOrientations
public import Review.NearFair.CircuitOverlap

@[expose] public section

/-!
# Higher-corank circuit motifs on canonical copy roots

A level-a signed copy partition plus one balanced circuit on distinct
root rows imposes a+1 independent relations. This represents the actual
second family (four-circuit) and part of the third family (six-circuit).
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev RootCircuitSupport {n : ℕ} (l : CopyPartition n) (r : ℕ) :=
  {B : Finset (CopyRoot l) // B.card = r}

def selectedRootRows {n r : ℕ} {l : CopyPartition n} (B : RootCircuitSupport l r) : Fin r ↪ CopyRoot l :=
  (B.val.orderEmbOfFin B.property).toEmbedding

def rootCircuitRows {n r : ℕ} {l : CopyPartition n} (B : RootCircuitSupport l r) : Fin r ↪ Fin n :=
  (selectedRootRows B).trans ⟨Subtype.val, Subtype.val_injective⟩

theorem rootCircuitRows_not_dependent {n r : ℕ} {l : CopyPartition n}
    (B : RootCircuitSupport l r) (i : Fin r) : rootCircuitRows B i ∉ copyDependent l :=
  (selectedRootRows B i).property

abbrev PartitionCircuitLabel (n a r : ℕ) :=
  Σ l : CopyLevelLabel n a, RootCircuitSupport l.val (r + 1) × (Fin r → Bool)

def partitionCircuitPattern {n a r : ℕ} (l : PartitionCircuitLabel n a r) (x : Fin n → Bool) : Prop :=
  copyPartitionPattern l.1.val x ∧ orientedCircuit r l.2.2 (fun i => x (rootCircuitRows l.2.1 i))

def partitionCircuitCoefficients {n a r : ℕ} (l : PartitionCircuitLabel n a r) (i : Fin (r + 1)) : ℝ :=
  copySign (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false l.2.2 i)

def partitionCircuitVector {n a r : ℕ} (l : PartitionCircuitLabel n a r) : Fin n → ℝ :=
  embeddedRelation (rootCircuitRows l.2.1) (partitionCircuitCoefficients l)

def partitionCircuitRelations {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    ({i // i ∈ copyDependent l.1.val} ⊕ Unit) → Fin n → ℝ :=
  Sum.elim (copyPartitionRelation l.1.val) (fun _ => partitionCircuitVector l)

def partitionCircuitSpace {n a r : ℕ} (l : PartitionCircuitLabel n a r) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (partitionCircuitRelations l))

theorem partitionCircuitVector_dependent {n a r : ℕ} (l : PartitionCircuitLabel n a r)
    (i : {i // i ∈ copyDependent l.1.val}) : partitionCircuitVector l i = 0 := by
  apply embeddedRelation_apply_off
  intro j he
  exact rootCircuitRows_not_dependent l.2.1 j (he.symm ▸ i.property)

theorem partitionCircuitVector_first {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    partitionCircuitVector l (rootCircuitRows l.2.1 0) = 1 := by
  rw [partitionCircuitVector, embeddedRelation_apply]
  rfl

theorem partitionCircuitRelations_independent {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    LinearIndependent ℝ (partitionCircuitRelations l) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hleft (j : {j // j ∈ copyDependent l.1.val}) : c (Sum.inl j) = 0 := by
    have hj := congrFun hc j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, partitionCircuitRelations, Sum.elim_inl, Sum.elim_inr,
      copyPartitionRelation_pivot, partitionCircuitVector_dependent, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true, add_zero] using hj
  have hright : c (Sum.inr ()) = 0 := by
    have hj := congrFun hc (rootCircuitRows l.2.1 0)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, partitionCircuitRelations, Sum.elim_inl, Sum.elim_inr,
      hleft, zero_mul, sum_const_zero, partitionCircuitVector_first, mul_one, zero_add] using hj
  cases i with
  | inl i => exact hleft i
  | inr i => cases i; exact hright

theorem partitionCircuitPattern_relations {n a r : ℕ} (l : PartitionCircuitLabel n a r)
    (x : Fin n → Bool) (hx : partitionCircuitPattern l x) :
    relationPattern (partitionCircuitRelations l) x := by
  intro i
  cases i with
  | inl i => exact copyPartitionPattern_relation l.1.val x hx.1 i
  | inr i =>
      let M : Fin n → Unit → Bool := fun j _ => x j
      have hv : partitionCircuitVector l ᵥ* signMatrixRect M = 0 := by
        rw [partitionCircuitVector, embeddedRelation_vecMul]
        funext k
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          signMatrixRect, M, partitionCircuitCoefficients]
          using orientedCircuit_real_relation l.2.2 (fun j => x (rootCircuitRows l.2.1 j)) hx.2
      exact congrFun hv ()

theorem partitionCircuit_event_forces_rank_defect {n a r c : ℕ}
    (l : PartitionCircuitLabel n a r) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (partitionCircuitPattern l) M) :
    (signMatrixRect M).rank + (a + 1) ≤ n := by
  have hc : Fintype.card {i // i ∈ copyDependent l.1.val} = a := by
    simp only [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact l.1.property
  have h := columnEvent_forces_rank_defect (partitionCircuitRelations l)
    (partitionCircuitRelations_independent l) M
    (fun j => partitionCircuitPattern_relations l _ (hM j))
  simpa only [Fintype.card_sum, Fintype.card_unit, hc, Fintype.card_fin] using h

theorem partitionCircuit_mass_half {n a r : ℕ} (l : PartitionCircuitLabel n a r) :
    columnMass (1 / 2) (partitionCircuitPattern l) =
      (1 / 2 : ℝ) ^ a * columnMass (1 / 2) (circuit (r + 1) 0) := by
  have h := copyPartition_mass_inter_half l.1.val
    (fun f => orientedCircuit r l.2.2 (fun i => f (selectedRootRows l.2.1 i)))
  change columnMass (1 / 2) (partitionCircuitPattern l) = _ at h
  rw [l.1.property, columnMass_embedding, orientedCircuit_mass_half] at h
  exact h

theorem card_rootCircuitSupport {n : ℕ} (l : CopyPartition n) (r : ℕ) :
    Fintype.card (RootCircuitSupport l r) = (n - copyDefect l).choose r := by
  rw [Fintype.card_subtype]
  have hpow : (univ : Finset (Finset (CopyRoot l))).filter (fun B => B.card = r) =
      (univ : Finset (CopyRoot l)).powersetCard r := by
    ext B
    simp
  rw [hpow, card_powersetCard, card_univ, card_copyRoot]

theorem card_partitionCircuitLabel (n a r : ℕ) :
    Fintype.card (PartitionCircuitLabel n a r) =
      Fintype.card (CopyLevelLabel n a) * ((n - a).choose (r + 1) * 2 ^ r) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, card_rootCircuitSupport]
  have hd (l : CopyLevelLabel n a) : copyDefect l.val = a := l.property
  simp_rw [hd]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

def partitionCircuitFirstMoment (p : ℝ) (n a r c : ℕ) : ℝ :=
  ∑ l : PartitionCircuitLabel n a r,
    prob (bernMat p (Fin n) (Fin c)) (columnEvent (partitionCircuitPattern l))

theorem partitionCircuitFirstMoment_half (n a r c : ℕ) :
    partitionCircuitFirstMoment (1 / 2) n a r c =
      (Fintype.card (CopyLevelLabel n a) * ((n - a).choose (r + 1) * 2 ^ r) : ℕ) *
        ((1 / 2 : ℝ) ^ a * columnMass (1 / 2) (circuit (r + 1) 0)) ^ c := by
  unfold partitionCircuitFirstMoment
  simp_rw [prob_columnEvent, partitionCircuit_mass_half]
  simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul, card_partitionCircuitLabel]

end

end NearFair
