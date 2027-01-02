module

public import Review.NearFair.HigherSecondUniform
public import Review.NearFair.PartitionThetaSpaces

@[expose] public section

/-!
# The first three structured scales at every fixed corank

The canonical union consists of level-k copy partitions, level-(k-1)
partitions with a four- or six-circuit on their roots, and level-(k-2)
partitions with a theta on their roots.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev HigherThirdLabel (n k : ℕ) :=
  HigherSecondLabel n k ⊕ (PartitionCircuitLabel n (k - 1) 5 ⊕ PartitionThetaLabel n (k - 2))

def higherThirdPattern {n k : ℕ} : HigherThirdLabel n k → (Fin n → Bool) → Prop :=
  Sum.elim higherSecondPattern (Sum.elim partitionCircuitPattern partitionThetaPattern)

def HigherThirdIndex {n k : ℕ} : HigherThirdLabel n k → Type
  | .inl l => HigherSecondIndex l
  | .inr (.inl l) => {i // i ∈ copyDependent l.1.val} ⊕ Unit
  | .inr (.inr l) => {i // i ∈ copyDependent l.1.val} ⊕ Fin 2

instance higherThirdIndexFintype {n k : ℕ} (l : HigherThirdLabel n k) : Fintype (HigherThirdIndex l) :=
  match l with
  | .inl l => inferInstanceAs (Fintype (HigherSecondIndex l))
  | .inr (.inl l) => inferInstanceAs (Fintype ({i // i ∈ copyDependent l.1.val} ⊕ Unit))
  | .inr (.inr l) => inferInstanceAs (Fintype ({i // i ∈ copyDependent l.1.val} ⊕ Fin 2))

def higherThirdRelations {n k : ℕ} (l : HigherThirdLabel n k) : HigherThirdIndex l → Fin n → ℝ :=
  match l with
  | .inl l => higherSecondRelations l
  | .inr (.inl l) => partitionCircuitRelations l
  | .inr (.inr l) => partitionThetaRelations l

def higherThirdSquareFirstMoment (p : ℝ) (n k : ℕ) : ℝ :=
  2 * (∑ l : PartitionCircuitLabel n (k - 1) 5, columnMass p (partitionCircuitPattern l) ^ n) +
    2 * (∑ l : PartitionThetaLabel n (k - 2), columnMass p (partitionThetaPattern l) ^ n)

def higherThirdStructuredEvent (n k : ℕ) : (Fin n → Fin n → Bool) → Prop :=
  twoSidedUnion (higherThirdPattern (n := n) (k := k))

theorem higherThirdStructuredEvent_iff {n k : ℕ} (M : Fin n → Fin n → Bool) :
    higherThirdStructuredEvent n k M ↔ higherSecondStructuredEvent n k M ∨
      (∃ l : PartitionCircuitLabel n (k - 1) 5, columnEvent (partitionCircuitPattern l) M) ∨
      (∃ l : PartitionCircuitLabel n (k - 1) 5,
        columnEvent (partitionCircuitPattern l) (fun i j => M j i)) ∨
      (∃ l : PartitionThetaLabel n (k - 2), columnEvent (partitionThetaPattern l) M) ∨
      (∃ l : PartitionThetaLabel n (k - 2), columnEvent (partitionThetaPattern l) (fun i j => M j i)) := by
  constructor
  · rintro ⟨⟨side, l⟩, hl⟩
    cases side <;> rcases l with l | (l | l)
    · exact Or.inl ⟨(false, l), hl⟩
    · exact Or.inr (Or.inl ⟨l, hl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl⟩)))
    · exact Or.inl ⟨(true, l), hl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨l, hl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl⟩)))
  · rintro (⟨⟨side, l⟩, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩)
    · refine ⟨(side, Sum.inl l), ?_⟩
      cases side <;> exact hl
    · exact ⟨(false, Sum.inr (Sum.inl l)), hl⟩
    · exact ⟨(true, Sum.inr (Sum.inl l)), hl⟩
    · exact ⟨(false, Sum.inr (Sum.inr l)), hl⟩
    · exact ⟨(true, Sum.inr (Sum.inr l)), hl⟩

theorem higherThirdIndex_card {n k : ℕ} (hk : 2 ≤ k) (l : HigherThirdLabel n k) :
    Fintype.card (HigherThirdIndex l) = k := by
  cases l with
  | inl l => exact higherSecondIndex_card (by omega) l
  | inr l =>
      cases l with
      | inl l =>
          change Fintype.card ({i // i ∈ copyDependent l.1.val} ⊕ Unit) = k
          simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [show (copyDependent l.1.val).card = k - 1 from l.1.property]
          omega
      | inr l =>
          change Fintype.card ({i // i ∈ copyDependent l.1.val} ⊕ Fin 2) = k
          simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [show (copyDependent l.1.val).card = k - 2 from l.1.property]
          omega

theorem higherThirdRelations_independent {n k : ℕ} (l : HigherThirdLabel n k) :
    LinearIndependent ℝ (higherThirdRelations l) := by
  cases l with
  | inl l => exact higherSecondRelations_independent l
  | inr l =>
      cases l with
      | inl l => exact partitionCircuitRelations_independent l
      | inr l => exact partitionThetaRelations_independent l

theorem higherThirdPattern_relations {n k : ℕ} (l : HigherThirdLabel n k)
    (x : Fin n → Bool) (hx : higherThirdPattern l x) :
    relationPattern (higherThirdRelations l) x := by
  cases l with
  | inl l => exact higherSecondPattern_relations l x hx
  | inr l =>
      cases l with
      | inl l => exact partitionCircuitPattern_relations l x hx
      | inr l => exact partitionThetaPattern_relations l x hx

theorem higherSecondSpace_ne_sixCircuit {n k : ℕ} (hk : 1 ≤ k)
    (l : HigherSecondLabel n k) (c : PartitionCircuitLabel n (k - 1) 5) :
    relationSpace (higherSecondRelations l) ≠ partitionCircuitSpace c := by
  cases l with
  | inl l => exact copyLevelSpace_ne_partitionCircuitSpace_of_lt (by decide) (by omega) l c
  | inr l =>
      intro he
      have h := partitionCircuit_size_eq_of_space_eq (by decide) (by decide) l c he
      omega

theorem higherSecondSpace_ne_partitionTheta {n k : ℕ} (hk : 2 ≤ k)
    (l : HigherSecondLabel n k) (t : PartitionThetaLabel n (k - 2)) :
    relationSpace (higherSecondRelations l) ≠ partitionThetaSpace t := by
  cases l with
  | inl l => exact copyLevelSpace_ne_partitionThetaSpace (by omega) l t
  | inr l => exact partitionCircuitSpace_ne_partitionThetaSpace (by decide) (by omega) l t

theorem higherThirdRelations_distinct {n k : ℕ} (hk : 2 ≤ k)
    (l l' : HigherThirdLabel n k) (hne : l ≠ l') :
    relationSpace (higherThirdRelations l) ≠ relationSpace (higherThirdRelations l') := by
  cases l with
  | inl l =>
      cases l' with
      | inl l' =>
          exact higherSecondRelations_distinct (by omega) l l'
            (fun he => hne (congrArg Sum.inl he))
      | inr l' =>
          cases l' with
          | inl l' => exact higherSecondSpace_ne_sixCircuit (by omega) l l'
          | inr l' => exact higherSecondSpace_ne_partitionTheta hk l l'
  | inr l =>
      cases l with
      | inl l =>
          cases l' with
          | inl l' => exact Ne.symm (higherSecondSpace_ne_sixCircuit (by omega) l' l)
          | inr l' =>
              cases l' with
              | inl l' =>
                  intro he
                  exact hne (congrArg (fun z => Sum.inr (Sum.inl z))
                    (partitionCircuitSpace_injective (by decide) he))
              | inr l' =>
                  exact partitionCircuitSpace_ne_partitionThetaSpace (by decide) (by omega) l l'
      | inr l =>
          cases l' with
          | inl l' => exact Ne.symm (higherSecondSpace_ne_partitionTheta hk l' l)
          | inr l' =>
              cases l' with
              | inl l' =>
                  exact Ne.symm (partitionCircuitSpace_ne_partitionThetaSpace (by decide) (by omega) l' l)
              | inr l' =>
                  intro he
                  exact hne (congrArg (fun z => Sum.inr (Sum.inr z)) (partitionThetaSpace_injective he))

theorem higherThirdFirstMoment_eq (p : ℝ) (n k : ℕ) :
    2 * (∑ l : HigherThirdLabel n k, columnMass p (higherThirdPattern l) ^ n) =
      copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
        higherThirdSquareFirstMoment p n k := by
  have hfirst := higherSecondFirstMoment_eq p n k
  simp only [Fintype.sum_sum_type] at hfirst
  unfold higherThirdSquareFirstMoment
  simp only [Fintype.sum_sum_type, higherThirdPattern, Sum.elim_inl, Sum.elim_inr]
  linarith

theorem higherThirdSquareFirstMoment_half (n k : ℕ) :
    higherThirdSquareFirstMoment (1 / 2) n k =
      64 * (Fintype.card (CopyLevelLabel n (k - 1)) : ℝ) * (n - (k - 1)).choose 6 *
        ((1 / 2 : ℝ) ^ (k - 1) * (5 / 16)) ^ n +
      960 * (Fintype.card (CopyLevelLabel n (k - 2)) : ℝ) * (n - (k - 2)).choose 6 *
        ((1 / 2 : ℝ) ^ (k - 2) * (5 / 32)) ^ n := by
  unfold higherThirdSquareFirstMoment
  simp_rw [partitionCircuit_mass_half, partitionTheta_mass_half]
  rw [six_circuit_mass_half]
  simp only [sum_const, card_univ, nsmul_eq_mul, card_partitionCircuitLabel, card_partitionThetaLabel]
  norm_num
  ring

theorem higherThirdStructured_probability_error_card {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (higherThirdStructuredEvent n k) -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
        higherThirdSquareFirstMoment p n k)| ≤
      (2 * (Fintype.card (HigherThirdLabel n k) : ℝ)) ^ 2 * h ^ ((k + 1) * n) := by
  have hb := higherTwoSidedUnion_probability_error HigherThirdIndex hk hn hp0 hp1 hh hh1 hp hpc
    higherThirdPattern higherThirdRelations higherThirdRelations_independent
    (higherThirdIndex_card hk) higherThirdPattern_relations (higherThirdRelations_distinct hk)
  rwa [higherThirdFirstMoment_eq] at hb

theorem higherThirdStructuredEvent_forces_rank_defect {n k : ℕ} (hk : 2 ≤ k)
    (M : Fin n → Fin n → Bool) (hM : higherThirdStructuredEvent n k M) :
    (signMatrixRect M).rank + k ≤ n := by
  obtain ⟨⟨side, l⟩, hl⟩ := hM
  have hrow (l : HigherThirdLabel n k) (M : Fin n → Fin n → Bool)
      (hM : columnEvent (higherThirdPattern l) M) : (signMatrixRect M).rank + k ≤ n := by
    have hb := columnEvent_forces_rank_defect (higherThirdRelations l)
      (higherThirdRelations_independent l) M (fun j => higherThirdPattern_relations l _ (hM j))
    simpa only [higherThirdIndex_card hk, Fintype.card_fin] using hb
  cases side
  · exact hrow l M hl
  · have h := hrow l (fun i j => M j i) hl
    change (signMatrixRect M).transpose.rank + k ≤ n at h
    simpa only [rank_transpose] using h

end

end NearFair
