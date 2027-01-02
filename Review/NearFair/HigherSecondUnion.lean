module

public import Review.NearFair.PartitionCircuitSpaces
public import Review.NearFair.HigherMotifBonferroni

@[expose] public section

/-!
# The second-scale structured union for every fixed corank

These are actual sign-matrix events, not a formal sum of labels. The
error accounts for all same-side and opposite-side intersections.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev HigherSecondLabel (n k : ℕ) := CopyLevelLabel n k ⊕ PartitionCircuitLabel n (k - 1) 3

def higherSecondPattern {n k : ℕ} : HigherSecondLabel n k → (Fin n → Bool) → Prop :=
  Sum.elim (fun l => copyPartitionPattern l.val) partitionCircuitPattern

def HigherSecondIndex {n k : ℕ} : HigherSecondLabel n k → Type
  | .inl l => {i // i ∈ copyDependent l.val}
  | .inr l => {i // i ∈ copyDependent l.1.val} ⊕ Unit

instance higherSecondIndexFintype {n k : ℕ} (l : HigherSecondLabel n k) : Fintype (HigherSecondIndex l) :=
  match l with
  | .inl l => inferInstanceAs (Fintype {i // i ∈ copyDependent l.val})
  | .inr l => inferInstanceAs (Fintype ({i // i ∈ copyDependent l.1.val} ⊕ Unit))

def higherSecondRelations {n k : ℕ} (l : HigherSecondLabel n k) : HigherSecondIndex l → Fin n → ℝ :=
  match l with
  | .inl l => copyPartitionRelation l.val
  | .inr l => partitionCircuitRelations l

def higherSecondSquareFirstMoment (p : ℝ) (n k : ℕ) : ℝ :=
  2 * ∑ l : PartitionCircuitLabel n (k - 1) 3, columnMass p (partitionCircuitPattern l) ^ n

def higherSecondStructuredEvent (n k : ℕ) : (Fin n → Fin n → Bool) → Prop :=
  twoSidedUnion (higherSecondPattern (n := n) (k := k))

theorem higherSecondIndex_card {n k : ℕ} (hk : 1 ≤ k) (l : HigherSecondLabel n k) :
    Fintype.card (HigherSecondIndex l) = k := by
  cases l with
  | inl l =>
      change Fintype.card {i // i ∈ copyDependent l.val} = k
      simpa only [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter, copyDefect] using l.property
  | inr l =>
      change Fintype.card ({i // i ∈ copyDependent l.1.val} ⊕ Unit) = k
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [show (copyDependent l.1.val).card = k - 1 from l.1.property]
      omega

theorem higherSecondRelations_independent {n k : ℕ} (l : HigherSecondLabel n k) :
    LinearIndependent ℝ (higherSecondRelations l) := by
  cases l with
  | inl l => exact copyPartitionRelations_independent l.val
  | inr l => exact partitionCircuitRelations_independent l

theorem higherSecondPattern_relations {n k : ℕ} (l : HigherSecondLabel n k)
    (x : Fin n → Bool) (hx : higherSecondPattern l x) :
    relationPattern (higherSecondRelations l) x := by
  cases l with
  | inl l => exact copyPartitionPattern_relation l.val x hx
  | inr l => exact partitionCircuitPattern_relations l x hx

theorem higherSecondRelations_distinct {n k : ℕ} (hk : 1 ≤ k)
    (l l' : HigherSecondLabel n k) (hne : l ≠ l') :
    relationSpace (higherSecondRelations l) ≠ relationSpace (higherSecondRelations l') := by
  cases l with
  | inl l =>
      cases l' with
      | inl l' =>
          intro he
          exact hne (congrArg Sum.inl (Subtype.ext (copyPartitionSpace_injective he)))
      | inr l' =>
          exact copyLevelSpace_ne_partitionCircuitSpace_of_lt (by decide) (by omega) l l'
  | inr l =>
      cases l' with
      | inl l' =>
          exact Ne.symm (copyLevelSpace_ne_partitionCircuitSpace_of_lt (by decide) (by omega) l' l)
      | inr l' =>
          intro he
          exact hne (congrArg Sum.inr (partitionCircuitSpace_injective (by decide) he))

theorem higherSecondFirstMoment_eq (p : ℝ) (n k : ℕ) :
    2 * (∑ l : HigherSecondLabel n k, columnMass p (higherSecondPattern l) ^ n) =
      copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k := by
  unfold copyLevelSquareFirstMoment higherSecondSquareFirstMoment
  simp only [Fintype.sum_sum_type, higherSecondPattern, Sum.elim_inl, Sum.elim_inr]
  ring

theorem higherSecondSquareFirstMoment_half (n k : ℕ) :
    higherSecondSquareFirstMoment (1 / 2) n k =
      16 * (Fintype.card (CopyLevelLabel n (k - 1)) : ℝ) * (n - (k - 1)).choose 4 *
        ((1 / 2 : ℝ) ^ (k - 1) * (3 / 8)) ^ n := by
  unfold higherSecondSquareFirstMoment
  simp_rw [partitionCircuit_mass_half]
  rw [four_circuit_mass_half]
  simp only [sum_const, card_univ, nsmul_eq_mul, card_partitionCircuitLabel]
  norm_num
  ring

theorem higherSecondStructuredEvent_iff {n k : ℕ} (M : Fin n → Fin n → Bool) :
    higherSecondStructuredEvent n k M ↔ copyLevelStructuredEvent n k M ∨
      (∃ l : PartitionCircuitLabel n (k - 1) 3, columnEvent (partitionCircuitPattern l) M) ∨
      (∃ l : PartitionCircuitLabel n (k - 1) 3,
        columnEvent (partitionCircuitPattern l) (fun i j => M j i)) := by
  constructor
  · rintro ⟨⟨side, l⟩, hl⟩
    cases side <;> cases l with
    | inl l => first
        | exact Or.inl ⟨(false, l), hl⟩
        | exact Or.inl ⟨(true, l), hl⟩
    | inr l => first
        | exact Or.inr (Or.inl ⟨l, hl⟩)
        | exact Or.inr (Or.inr ⟨l, hl⟩)
  · rintro (⟨⟨side, l⟩, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩)
    · refine ⟨(side, Sum.inl l), ?_⟩
      cases side <;> exact hl
    · exact ⟨(false, Sum.inr l), hl⟩
    · exact ⟨(true, Sum.inr l), hl⟩

theorem higherSecondStructured_probability_error_card {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (higherSecondStructuredEvent n k) -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k)| ≤
      (2 * (Fintype.card (HigherSecondLabel n k) : ℝ)) ^ 2 * h ^ ((k + 1) * n) := by
  have hb := higherTwoSidedUnion_probability_error HigherSecondIndex hk hn hp0 hp1 hh hh1 hp hpc
    higherSecondPattern higherSecondRelations higherSecondRelations_independent
    (higherSecondIndex_card (by omega)) higherSecondPattern_relations
    (higherSecondRelations_distinct (by omega))
  rwa [higherSecondFirstMoment_eq] at hb

theorem higherSecondStructuredEvent_forces_rank_defect {n k : ℕ} (hk : 1 ≤ k)
    (M : Fin n → Fin n → Bool) (hM : higherSecondStructuredEvent n k M) :
    (signMatrixRect M).rank + k ≤ n := by
  obtain ⟨⟨side, l⟩, hl⟩ := hM
  have hrow (l : HigherSecondLabel n k) (M : Fin n → Fin n → Bool)
      (hM : columnEvent (higherSecondPattern l) M) : (signMatrixRect M).rank + k ≤ n := by
    have hb := columnEvent_forces_rank_defect (higherSecondRelations l)
      (higherSecondRelations_independent l) M (fun j => higherSecondPattern_relations l _ (hM j))
    simpa only [higherSecondIndex_card hk, Fintype.card_fin] using hb
  cases side
  · exact hrow l M hl
  · have h := hrow l (fun i j => M j i) hl
    change (signMatrixRect M).transpose.rank + k ≤ n at h
    simpa only [rank_transpose] using h

end

end NearFair
