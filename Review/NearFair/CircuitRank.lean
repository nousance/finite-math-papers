module

public import Review.NearFair.ThetaLabels

@[expose] public section

/-!
# Circuit labels force the actual rank event

The coefficients are explicit row relations. Their independence follows from
distinct pivots, so this file connects the finite label events to real rank.
-/

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

def embeddedRelation {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (e : κ ↪ ι) (a : κ → ℝ) : ι → ℝ :=
  ∑ i, a i • Pi.single (e i) 1

theorem embeddedRelation_apply {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (e : κ ↪ ι) (a : κ → ℝ) (i : κ) : embeddedRelation e a (e i) = a i := by
  classical
  simp [embeddedRelation, Finset.sum_apply, Pi.single_apply, e.injective.eq_iff]

theorem embeddedRelation_apply_off {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (e : κ ↪ ι) (a : κ → ℝ) (j : ι) (h : ∀ i, e i ≠ j) :
    embeddedRelation e a j = 0 := by
  classical
  simp [embeddedRelation, Finset.sum_apply, fun i => Ne.symm (h i)]

theorem embeddedRelation_vecMul {ι κ Λ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (e : κ ↪ ι) (a : κ → ℝ) (A : Matrix ι Λ ℝ) :
    embeddedRelation e a ᵥ* A = ∑ i, a i • A (e i) := by
  simp [embeddedRelation, sum_vecMul, smul_vecMul, Matrix.row]

theorem two_relations_independent_of_pivots {ι : Type*}
    (u v : ι → ℝ) (i j : ι) (hu : u i ≠ 0) (hv : v i = 0) (hvj : v j ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  have h0 : c 0 * u i = 0 := by
    simpa [Fin.sum_univ_two, hv] using congrFun hc i
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hu
  have h1 : c 1 * v j = 0 := by
    simpa [Fin.sum_univ_two, hc0] using congrFun hc j
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hvj
  fin_cases k
  · exact hc0
  · exact hc1

theorem copySign_ne_zero (b : Bool) : copySign b ≠ 0 := by
  cases b <;> norm_num [copySign]

theorem orientedCircuit_real_relation {r : ℕ} (σ : Fin r → Bool)
    (x : Fin (r + 1) → Bool) (hx : orientedCircuit r σ x) :
    (∑ i, copySign (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false σ i) * (if x i then (1 : ℝ) else -1)) = 0 := by
  have hz : (∑ i : Fin (r + 1),
      signInt (xor (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false σ i) (x i))) = 0 := by
    simpa [orientedCircuit, circuit] using hx
  simp only [signInt] at hz
  have hzR : (∑ i : Fin (r + 1),
      (if xor (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false σ i) (x i)
        then (1 : ℝ) else -1)) = 0 := by exact_mod_cast hz
  simpa only [sign_xor_eq] using hzR

/-- Every canonical copy-and-circuit label forces two independent row
relations, for arbitrary rectangular dimensions and every bias. -/
theorem copyCircuit_event_forces_rank_defect {n r c : ℕ}
    (l : CopyCircuitLabel n r) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (copyCircuitPattern l) M) :
    (signMatrixRect M).rank + 2 ≤ n := by
  let i := selectedRows l.1 0
  let j := selectedRows l.1 1
  let e := circuitRows l.2.2.1
  let a : Fin (r + 1) → ℝ := fun t => copySign (Fin.cons (α := fun _ : Fin (r + 1) => Bool) false l.2.2.2 t)
  let u := copyRelation (copySign l.2.1) i j
  let v := embeddedRelation e a
  have hij : i ≠ j := (selectedRows l.1).injective.ne (by decide)
  have hu : u j ≠ 0 := by simp [u, copyRelation, Ne.symm hij]
  have hv : v j = 0 := embeddedRelation_apply_off e a j (circuitRows_ne_dependent l.2.2.1)
  have hv0 : v (e 0) ≠ 0 := by
    change embeddedRelation e a (e 0) ≠ 0
    rw [embeddedRelation_apply]
    exact copySign_ne_zero _
  have hind := two_relations_independent_of_pivots u v j (e 0) hu hv hv0
  have hrel : ∀ t : Fin 2, (![u, v] t) ᵥ* signMatrixRect M = 0 := by
    intro t
    fin_cases t
    · exact UniformCorank.proportional_row_vecMul_eq_zero (signMatrixRect M) (copySign l.2.1)
        (signMatrix_rows_proportional_of_xor M l.2.1 i j (fun k => (hM k).1))
    · change embeddedRelation e a ᵥ* signMatrixRect M = 0
      rw [embeddedRelation_vecMul]
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, signMatrixRect]
        using orientedCircuit_real_relation l.2.2.2 (fun t => M (e t) k) ((hM k).2)
  simpa using rank_add_card_le_of_relations (signMatrixRect M) ![u, v] hind hrel

end

end NearFair
