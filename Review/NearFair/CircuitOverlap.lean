module

public import Review.NearFair.CircuitSpaces
public import Review.NearFair.RelationIntersections

@[expose] public section

/-!
# Genuine intersections of copy-and-circuit labels

The canonical-space identification supplies the missing rank-three
constraint for different labels. No remainder estimate is assumed here.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def copyCircuitRelations {n r : ℕ} (l : CopyCircuitLabel n r) : Fin 2 → Fin n → ℝ :=
  ![copyCircuitU l, copyCircuitV l]

theorem copyCircuitRelations_independent {n r : ℕ} (l : CopyCircuitLabel n r) :
    LinearIndependent ℝ (copyCircuitRelations l) := by
  apply two_relations_independent_of_pivots (copyCircuitU l) (copyCircuitV l)
    (selectedRows l.1 1) (circuitRows l.2.2.1 0)
  · rw [copyCircuitU_at_deleted]
    exact one_ne_zero
  · exact copyCircuitV_at_deleted l
  · rw [copyCircuitV_at_first]
    exact one_ne_zero

theorem copyCircuitRelations_space {n r : ℕ} (l : CopyCircuitLabel n r) :
    twoRelationSpace (copyCircuitRelations l) = copyCircuitSpace l := by
  unfold twoRelationSpace copyCircuitRelations copyCircuitSpace
  rw [Matrix.range_cons_cons_empty]

theorem copyCircuitPattern_relations {n r : ℕ} (l : CopyCircuitLabel n r)
    (x : Fin n → Bool) (hx : copyCircuitPattern l x) :
    relationPattern (copyCircuitRelations l) x := by
  let M : Fin n → Unit → Bool := fun i _ => x i
  have hu : copyCircuitU l ᵥ* signMatrixRect M = 0 :=
    UniformCorank.proportional_row_vecMul_eq_zero (signMatrixRect M) (copySign l.2.1)
      (signMatrix_rows_proportional_of_xor M l.2.1
        (selectedRows l.1 0) (selectedRows l.1 1) (fun _ => hx.1))
  have hv : copyCircuitV l ᵥ* signMatrixRect M = 0 := by
    rw [copyCircuitV, embeddedRelation_vecMul]
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      signMatrixRect, M, copyCircuitCoeffs]
      using orientedCircuit_real_relation l.2.2.2 (fun t => x (circuitRows l.2.2.1 t)) hx.2
  intro t
  fin_cases t
  · exact congrFun hu ()
  · exact congrFun hv ()

theorem copyCircuitPattern_inter_le {n r : ℕ} (hr : 3 ≤ r) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : CopyCircuitLabel n r) (hne : l ≠ l') :
    columnMass p (fun x => copyCircuitPattern l x ∧ copyCircuitPattern l' x) ≤ h ^ 3 := by
  have himp (x : Fin n → Bool) (hx : copyCircuitPattern l x ∧ copyCircuitPattern l' x) :=
    And.intro (copyCircuitPattern_relations l x hx.1) (copyCircuitPattern_relations l' x hx.2)
  apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg himp).trans
  apply twoRelation_inter_mass_le hp0 hp1 hh hh1 hp hpc
    (copyCircuitRelations l) (copyCircuitRelations l')
    (copyCircuitRelations_independent l) (copyCircuitRelations_independent l')
  rw [copyCircuitRelations_space, copyCircuitRelations_space]
  exact fun he => hne (copyCircuitSpace_injective hr he)

theorem copyCircuitPattern_inter_different_sizes_le {n r r' : ℕ} (hr : 3 ≤ r)
    (hsize : r ≠ r') {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r') :
    columnMass p (fun x => copyCircuitPattern l x ∧ copyCircuitPattern l' x) ≤ h ^ 3 := by
  have himp (x : Fin n → Bool) (hx : copyCircuitPattern l x ∧ copyCircuitPattern l' x) :=
    And.intro (copyCircuitPattern_relations l x hx.1) (copyCircuitPattern_relations l' x hx.2)
  apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg himp).trans
  apply twoRelation_inter_mass_le hp0 hp1 hh hh1 hp hpc
    (copyCircuitRelations l) (copyCircuitRelations l')
    (copyCircuitRelations_independent l) (copyCircuitRelations_independent l')
  rw [copyCircuitRelations_space, copyCircuitRelations_space]
  exact fun he => hsize (copyCircuit_size_eq_of_space_eq hr l l' he)

theorem prob_copyCircuitCross_le {n r r' : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l : CopyCircuitLabel n r) (l' : CopyCircuitLabel n r') :
    prob (bernMat p (Fin n) (Fin n)) (fun M =>
      columnEvent (copyCircuitPattern l) M ∧
      columnEvent (copyCircuitPattern l') (fun i j => M j i)) ≤ h ^ (4 * n - 4) := by
  apply (prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg ?_).trans
    (prob_twoRelationCross_le hp0 hp1 hh hp hpc
      (copyCircuitRelations l) (copyCircuitRelations l')
      (copyCircuitRelations_independent l) (copyCircuitRelations_independent l'))
  intro M hM
  exact ⟨fun j => copyCircuitPattern_relations l _ (hM.1 j),
    fun j => copyCircuitPattern_relations l' _ (hM.2 j)⟩

end

end NearFair
