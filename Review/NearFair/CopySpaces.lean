module

public import Review.NearFair.CircuitOverlap

@[expose] public section

/-!
# Separation of elementary and circuit relation spaces

Elementary labels have two independent two-sparse relations. A copy and
a circuit have only one two-sparse direction, so their spaces differ.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def copy2Relations {n : ℕ} : Copy2Label n → Fin 2 → Fin n → ℝ
  | Sum.inl (s, a, b) =>
      ![copyRelation (copySign a) (selectedRows s 0) (selectedRows s 1),
        copyRelation (copySign b) (selectedRows s 0) (selectedRows s 2)]
  | Sum.inr (s, t, a, b) =>
      if t = 0 then
        ![copyRelation (copySign a) (selectedRows s 0) (selectedRows s 1),
          copyRelation (copySign b) (selectedRows s 2) (selectedRows s 3)]
      else if t = 1 then
        ![copyRelation (copySign a) (selectedRows s 0) (selectedRows s 2),
          copyRelation (copySign b) (selectedRows s 1) (selectedRows s 3)]
      else
        ![copyRelation (copySign a) (selectedRows s 0) (selectedRows s 3),
          copyRelation (copySign b) (selectedRows s 1) (selectedRows s 2)]

theorem copy2Relations_independent {n : ℕ} (l : Copy2Label n) :
    LinearIndependent ℝ (copy2Relations l) := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · apply two_copy_relations_independent <;> exact (selectedRows s).injective.ne (by decide)
  · fin_cases t <;> dsimp only [copy2Relations]
    all_goals apply two_copy_relations_independent <;> exact (selectedRows s).injective.ne (by decide)

theorem copy2Relations_sparse {n : ℕ} (l : Copy2Label n) (i : Fin 2) :
    (realSupport (copy2Relations l i)).card ≤ 2 := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · fin_cases i
    all_goals
      change (realSupport (copyRelation (copySign _) (selectedRows s _) (selectedRows s _))).card ≤ 2
      rw [realSupport_copyRelation _ (copySign_ne_zero _) _ _
        ((selectedRows s).injective.ne (by decide))]
      rw [Finset.card_pair ((selectedRows s).injective.ne (by decide))]
  · fin_cases t <;> fin_cases i
    all_goals
      change (realSupport (copyRelation (copySign _) (selectedRows s _) (selectedRows s _))).card ≤ 2
      rw [realSupport_copyRelation _ (copySign_ne_zero _) _ _
        ((selectedRows s).injective.ne (by decide))]
      rw [Finset.card_pair ((selectedRows s).injective.ne (by decide))]

theorem copyRelation_zero_of_xor {n : ℕ} (a : Bool) (i j : Fin n)
    (x : Fin n → Bool) (hx : x j = xor a (x i)) :
    (∑ k, copyRelation (copySign a) i j k * (if x k then (1 : ℝ) else -1)) = 0 := by
  let M : Fin n → Unit → Bool := fun k _ => x k
  exact congrFun (UniformCorank.proportional_row_vecMul_eq_zero (signMatrixRect M)
    (copySign a) (signMatrix_rows_proportional_of_xor M a i j (fun _ => hx))) ()

theorem copy2Pattern_relations {n : ℕ} (l : Copy2Label n)
    (x : Fin n → Bool) (hx : copy2Pattern l x) :
    relationPattern (copy2Relations l) x := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · intro i
    fin_cases i
    · exact copyRelation_zero_of_xor _ _ _ x hx.1
    · exact copyRelation_zero_of_xor _ _ _ x hx.2
  · fin_cases t <;> intro i <;> fin_cases i
    · exact copyRelation_zero_of_xor _ _ _ x hx.1
    · exact copyRelation_zero_of_xor _ _ _ x hx.2
    · exact copyRelation_zero_of_xor _ _ _ x hx.1
    · exact copyRelation_zero_of_xor _ _ _ x hx.2
    · exact copyRelation_zero_of_xor _ _ _ x hx.1
    · exact copyRelation_zero_of_xor _ _ _ x hx.2

theorem copy2_space_ne_copyCircuitSpace {n r : ℕ} (hr : 3 ≤ r)
    (l : Copy2Label n) (c : CopyCircuitLabel n r) :
    twoRelationSpace (copy2Relations l) ≠ copyCircuitSpace c := by
  intro he
  have hsub : twoRelationSpace (copy2Relations l) ≤
      Submodule.span ℝ ({copyCircuitU c} : Set (Fin n → ℝ)) := by
    apply Submodule.span_le.mpr
    rintro w ⟨i, rfl⟩
    have hm : copy2Relations l i ∈ copyCircuitSpace c :=
      he ▸ Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨a, ha⟩ := sparse_two_mem_copyCircuitSpace hr c _ (copy2Relations_sparse l i) hm
    rw [← ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hd := Submodule.finrank_mono hsub
  have hleft : Module.finrank ℝ (twoRelationSpace (copy2Relations l)) = 2 := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (copy2Relations l))) = 2
    rw [finrank_span_eq_card (copy2Relations_independent l), Fintype.card_fin]
  rw [hleft, finrank_span_singleton (copyCircuitU_ne_zero c)] at hd
  omega

theorem copy2_copyCircuit_inter_le {n r : ℕ} (hr : 3 ≤ r) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) (l : Copy2Label n) (c : CopyCircuitLabel n r) :
    columnMass p (fun x => copy2Pattern l x ∧ copyCircuitPattern c x) ≤ h ^ 3 := by
  have himp (x : Fin n → Bool) (hx : copy2Pattern l x ∧ copyCircuitPattern c x) :=
    And.intro (copy2Pattern_relations l x hx.1) (copyCircuitPattern_relations c x hx.2)
  apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg himp).trans
  apply twoRelation_inter_mass_le hp0 hp1 hh hh1 hp hpc
    (copy2Relations l) (copyCircuitRelations c)
    (copy2Relations_independent l) (copyCircuitRelations_independent c)
  rw [copyCircuitRelations_space]
  exact copy2_space_ne_copyCircuitSpace hr l c

end

end NearFair
