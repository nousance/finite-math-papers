module

public import Review.NearFair.HigherThirdBounds
public import Review.NearFair.CircuitCover
public import Review.NearFair.Analytic.ThetaCover
public import Review.NearFair.General.StrippingProbability

@[expose] public section

/-!
# Lifting genuine root-core motifs to the original matrix

Copy columns preserve every homogeneous circuit and theta relation.
The canonical root-label reduction therefore works for arbitrary row
and column copy defects, including the b=0 strata of the scale proof.
-/

namespace NearFair.General

open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical

noncomputable section

theorem exists_rootCircuit_support_permutation {m a q : ℕ} (l : CopyLevelLabel m a)
    (e : Fin q ↪ CopyRoot l.val) :
    ∃ B : RootCircuitSupport l.val q, ∃ π : Equiv.Perm (Fin q), ∀ i, selectedRootRows B (π i) = e i := by
  let B : RootCircuitSupport l.val q := ⟨univ.map e, by simp⟩
  let f := B.val.orderIsoOfFin B.property
  let g : Fin q → B.val := fun i => ⟨e i, mem_map.mpr ⟨i, mem_univ i, rfl⟩⟩
  let π : Fin q → Fin q := fun i => f.symm (g i)
  have hπe (i : Fin q) : selectedRootRows B (π i) = e i := by
    exact congrArg Subtype.val (f.apply_symm_apply (g i))
  have hπ : Function.Injective π := by
    intro i j hij
    apply e.injective
    rw [← hπe i, ← hπe j, hij]
  exact ⟨B, Equiv.ofBijective π hπ.bijective_of_finite, hπe⟩

theorem root_circuit_has_partition_label {m n a q : ℕ}
    (l : CopyLevelLabel m a) (W : Fin m → Fin n → Bool)
    (hcopy : columnEvent (copyPartitionPattern l.val) W)
    (e : Fin (q + 1) ↪ CopyRoot l.val) (σ : Fin (q + 1) → Bool)
    (hcircuit : ∀ j, (∑ i, copySign (σ i) * signMatrixRect W (e i).val j) = 0) :
    ∃ L : PartitionCircuitLabel m a q, columnEvent (partitionCircuitPattern L) W := by
  obtain ⟨B, π, hπ⟩ := exists_rootCircuit_support_permutation l e
  let σ' : Fin (q + 1) → Bool := fun i => σ (π.symm i)
  obtain ⟨τ, hτ⟩ := normalize_circuit_orientation σ'
  refine ⟨⟨l, B, τ⟩, fun j => ⟨hcopy j, ?_⟩⟩
  apply hτ (fun i => W (rootCircuitRows B i) j)
  calc
    (∑ i, copySign (σ' i) * (if W (rootCircuitRows B i) j then (1 : ℝ) else -1)) =
        ∑ i, copySign (σ' (π i)) * (if W (rootCircuitRows B (π i)) j then (1 : ℝ) else -1) :=
      (Equiv.sum_comp π _).symm
    _ = ∑ i, copySign (σ i) * signMatrixRect W (e i).val j := by
      apply sum_congr rfl
      intro i _
      have he : rootCircuitRows B (π i) = (e i).val := congrArg Subtype.val (hπ i)
      simp only [σ', π.symm_apply_apply, he, signMatrixRect]
    _ = 0 := hcircuit j

theorem retainedCore_circuit_lifts {m n q : ℕ}
    (r : CopyPartition m) (c : CopyPartition n) (W : Fin m → Fin n → Bool)
    (hW : CopyStructure r c W) (hc : HasBalancedCircuit (q + 1) (retainedCore r c W)) :
    ∃ L : PartitionCircuitLabel m (copyDefect r) q, columnEvent (partitionCircuitPattern L) W := by
  obtain ⟨e, σ, he⟩ := hc
  let l : CopyLevelLabel m (copyDefect r) := ⟨r, rfl⟩
  let e' : Fin (q + 1) ↪ CopyRoot r := e.trans (copyRootEquivFin r).symm.toEmbedding
  apply root_circuit_has_partition_label l W hW.1 e' σ
  intro j
  let jr : CopyRoot c := copyRootIndex c j
  let jc : Fin (n - copyDefect c) := copyRootEquivFin c jr
  have hcore := he jc
  change (∑ i, copySign (σ i) * signMatrixRect W
    ((copyRootEquivFin r).symm (e i)).val ((copyRootEquivFin c).symm jc).val) = 0 at hcore
  have hjc : ((copyRootEquivFin c).symm jc).val = copyParent c j := by
    simp only [jc, Equiv.symm_apply_apply]
    rfl
  rw [hjc] at hcore
  calc
    (∑ i, copySign (σ i) * signMatrixRect W (e' i).val j) =
        ∑ i, copySign (copyOrientation c j) *
          (copySign (σ i) * signMatrixRect W (e' i).val (copyParent c j)) := by
      apply sum_congr rfl
      intro i _
      have hw : W (e' i).val j = xor (copyOrientation c j) (W (e' i).val (copyParent c j)) := hW.2 (e' i).val j
      change copySign (σ i) * (if W (e' i).val j then (1 : ℝ) else -1) =
        copySign (copyOrientation c j) *
          (copySign (σ i) * (if W (e' i).val (copyParent c j) then (1 : ℝ) else -1))
      rw [hw, sign_xor_eq]
      ring
    _ = copySign (copyOrientation c j) *
        (∑ i, copySign (σ i) * signMatrixRect W (e' i).val (copyParent c j)) := (mul_sum ..).symm
    _ = 0 := by rw [show (∑ i, copySign (σ i) * signMatrixRect W (e' i).val (copyParent c j)) = 0 from hcore, mul_zero]

theorem retainedCore_theta_lifts {m n : ℕ}
    (r : CopyPartition m) (c : CopyPartition n) (W : Fin m → Fin n → Bool)
    (hW : CopyStructure r c W) (t : ThetaLabel (m - copyDefect r))
    (ht : columnEvent (thetaLabelPattern t) (retainedCore r c W)) :
    ∃ L : PartitionThetaLabel m (copyDefect r), columnEvent (partitionThetaPattern L) W := by
  let l : CopyLevelLabel m (copyDefect r) := ⟨r, rfl⟩
  let oldRoots := (copyRootEquivFin r).symm
  let newRoots := copyLevelRootEquiv l
  let e : Fin 6 ↪ Fin (m - copyDefect r) :=
    (thetaEmbedding t).trans (oldRoots.trans newRoots.symm).toEmbedding
  obtain ⟨t', ht'⟩ := theta_has_canonical_label e (thetaSigns t)
  refine ⟨⟨l, t'⟩, fun j => ⟨hW.1 j, ?_⟩⟩
  apply (ht' (fun i => W (copyLevelRootEmbedding l i) j)).mp
  have he (i : Fin 6) : copyLevelRootEmbedding l (e i) = (oldRoots (thetaEmbedding t i)).val := by
    change (newRoots (newRoots.symm (oldRoots (thetaEmbedding t i)))).val = _
    rw [newRoots.apply_symm_apply]
  simp_rw [he]
  let jr : CopyRoot c := copyRootIndex c j
  let jc : Fin (n - copyDefect c) := copyRootEquivFin c jr
  have hcore := ht jc
  change theta (fun i => xor (thetaSigns t i)
    (W (oldRoots (thetaEmbedding t i)).val ((copyRootEquivFin c).symm jc).val)) at hcore
  have hjc : ((copyRootEquivFin c).symm jc).val = copyParent c j := by
    simp only [jc, Equiv.symm_apply_apply]
    rfl
  rw [hjc] at hcore
  have hf : (fun i => xor (thetaSigns t i) (W (oldRoots (thetaEmbedding t i)).val j)) =
      (fun i => xor (copyOrientation c j)
        (xor (thetaSigns t i) (W (oldRoots (thetaEmbedding t i)).val (copyParent c j)))) := by
    funext i
    have hw : W (oldRoots (thetaEmbedding t i)).val j = xor (copyOrientation c j)
        (W (oldRoots (thetaEmbedding t i)).val (copyParent c j)) :=
      hW.2 (oldRoots (thetaEmbedding t i)).val j
    rw [hw]
    exact Bool.xor_left_comm _ _ _
  rw [hf]
  exact (theta_global_flip (copyOrientation c j) _).mpr hcore

theorem retainedCore_four_implies_higherSecond {n k : ℕ}
    (r c : CopyPartition n) (W : Fin n → Fin n → Bool)
    (hW : CopyStructure r c W) (hr : copyDefect r = k - 1)
    (hc : HasBalancedCircuit 4 (retainedCore r c W)) : higherSecondStructuredEvent n k W := by
  have h := retainedCore_circuit_lifts (q := 3) r c W hW hc
  rw [hr] at h
  obtain ⟨L, hL⟩ := h
  exact (higherSecondStructuredEvent_iff W).mpr (Or.inr (Or.inl ⟨L, hL⟩))

theorem retainedCore_six_implies_higherThird {n k : ℕ}
    (r c : CopyPartition n) (W : Fin n → Fin n → Bool)
    (hW : CopyStructure r c W) (hr : copyDefect r = k - 1)
    (hc : HasBalancedCircuit 6 (retainedCore r c W)) : higherThirdStructuredEvent n k W := by
  have h := retainedCore_circuit_lifts (q := 5) r c W hW hc
  rw [hr] at h
  obtain ⟨L, hL⟩ := h
  exact (higherThirdStructuredEvent_iff W).mpr (Or.inr (Or.inl ⟨L, hL⟩))

theorem retainedCore_theta_implies_higherThird {n k : ℕ}
    (r c : CopyPartition n) (W : Fin n → Fin n → Bool)
    (hW : CopyStructure r c W) (hr : copyDefect r = k - 2)
    (hc : ∃ t, columnEvent (thetaLabelPattern t) (retainedCore r c W)) :
    higherThirdStructuredEvent n k W := by
  obtain ⟨t, ht⟩ := hc
  have h := retainedCore_theta_lifts r c W hW t ht
  rw [hr] at h
  obtain ⟨L, hL⟩ := h
  exact (higherThirdStructuredEvent_iff W).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨L, hL⟩))))

theorem no_higherSecond_core_no_four {n k : ℕ}
    (r c : CopyPartition n) (W : Fin n → Fin n → Bool)
    (hW : CopyStructure r c W) (hr : copyDefect r = k - 1)
    (hno : ¬higherSecondStructuredEvent n k W) : ¬HasBalancedCircuit 4 (retainedCore r c W) :=
  fun hc => hno (retainedCore_four_implies_higherSecond r c W hW hr hc)

theorem no_higherThird_core_no_four {n k : ℕ}
    (r c : CopyPartition n) (W : Fin n → Fin n → Bool)
    (hW : CopyStructure r c W) (hr : copyDefect r = k - 1)
    (hno : ¬higherThirdStructuredEvent n k W) : ¬HasBalancedCircuit 4 (retainedCore r c W) := by
  intro hc
  exact hno ((higherThirdStructuredEvent_iff W).mpr
    (Or.inl (retainedCore_four_implies_higherSecond r c W hW hr hc)))

theorem no_higherThird_core_no_six {n k : ℕ}
    (r c : CopyPartition n) (W : Fin n → Fin n → Bool)
    (hW : CopyStructure r c W) (hr : copyDefect r = k - 1)
    (hno : ¬higherThirdStructuredEvent n k W) : ¬HasBalancedCircuit 6 (retainedCore r c W) :=
  fun hc => hno (retainedCore_six_implies_higherThird r c W hW hr hc)

theorem no_higherThird_core_no_theta {n k : ℕ}
    (r c : CopyPartition n) (W : Fin n → Fin n → Bool)
    (hW : CopyStructure r c W) (hr : copyDefect r = k - 2)
    (hno : ¬higherThirdStructuredEvent n k W) : NoThetaRows (retainedCore r c W) :=
  fun hc => hno (retainedCore_theta_implies_higherThird r c W hW hr hc)

end

end NearFair.General
