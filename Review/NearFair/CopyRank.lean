module

public import Review.NearFair.CopyLabels
public import Review.UniformCorank.DeletedRow

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

def copyRelation {ι : Type*} [DecidableEq ι] (c : ℝ) (i j : ι) : ι → ℝ :=
  Pi.single j 1 - c • Pi.single i 1

/-- Two copy relations are independent whenever their two dependent rows
are distinct and neither is used as a representative row. Representatives
may coincide, covering the triple labels. -/
theorem two_copy_relations_independent {ι : Type*} [DecidableEq ι]
    (a b : ℝ) (i i' j j' : ι)
    (hij : i ≠ j) (hij' : i ≠ j') (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj : j ≠ j') :
    LinearIndependent ℝ ![copyRelation a i j, copyRelation b i' j'] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  have h0 := congrFun hc j
  have h1 := congrFun hc j'
  simp [Fin.sum_univ_two, copyRelation, hjj, Ne.symm hjj,
    Ne.symm hij, Ne.symm hij', Ne.symm hi'j, Ne.symm hi'j'] at h0 h1
  fin_cases k
  · exact h0
  · exact h1

theorem rank_add_two_le_of_copy_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix ι κ ℝ)
    (a b : ℝ) (i i' j j' : ι)
    (hij : i ≠ j) (hij' : i ≠ j') (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj : j ≠ j')
    (hrow : A j = a • A i) (hrow' : A j' = b • A i') :
    A.rank + 2 ≤ Fintype.card ι := by
  have hi := two_copy_relations_independent a b i i' j j' hij hij' hi'j hi'j' hjj
  have hrel : ∀ l : Fin 2, (![copyRelation a i j, copyRelation b i' j'] l) ᵥ* A = 0 := by
    intro l
    fin_cases l
    · exact UniformCorank.proportional_row_vecMul_eq_zero A a hrow
    · exact UniformCorank.proportional_row_vecMul_eq_zero A b hrow'
  simpa using rank_add_card_le_of_relations A _ hi hrel

def copySign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor_eq (a b : Bool) :
    (if xor a b then (1 : ℝ) else -1) = copySign a * (if b then 1 else -1) := by
  cases a <;> cases b <;> norm_num [copySign]

theorem signMatrix_rows_proportional_of_xor {ι κ : Type*} (M : ι → κ → Bool)
    (a : Bool) (i j : ι) (h : ∀ k, M j k = xor a (M i k)) :
    signMatrixRect M j = copySign a • signMatrixRect M i := by
  funext k
  change (if M j k then (1 : ℝ) else -1) = copySign a * (if M i k then 1 else -1)
  rw [h k, sign_xor_eq]

theorem triple_event_forces_rank_defect {n c : ℕ}
    (s : RowSupport n 3) (a b : Bool) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (copy2Pattern (Sum.inl (s, a, b))) M) :
    (signMatrixRect M).rank + 2 ≤ n := by
  let e := selectedRows s
  have he : Function.Injective e := e.injective
  have hrow : signMatrixRect M (e 1) = copySign a • signMatrixRect M (e 0) := by
    apply signMatrix_rows_proportional_of_xor
    intro k
    exact (hM k).1
  have hrow' : signMatrixRect M (e 2) = copySign b • signMatrixRect M (e 0) := by
    apply signMatrix_rows_proportional_of_xor
    intro k
    exact (hM k).2
  have h := rank_add_two_le_of_copy_rows (signMatrixRect M) (copySign a) (copySign b)
    (e 0) (e 0) (e 1) (e 2)
    (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide))
    (he.ne (by decide)) (he.ne (by decide)) hrow hrow'
  simpa using h

theorem pair_event_forces_rank_defect {n c : ℕ}
    (s : RowSupport n 4) (t : Fin 3) (a b : Bool) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (copy2Pattern (Sum.inr (s, t, a, b))) M) :
    (signMatrixRect M).rank + 2 ≤ n := by
  let e := selectedRows s
  have he : Function.Injective e := e.injective
  fin_cases t
  · have hrow : signMatrixRect M (e 1) = copySign a • signMatrixRect M (e 0) :=
      signMatrix_rows_proportional_of_xor M a (e 0) (e 1) (fun k => (hM k).1)
    have hrow' : signMatrixRect M (e 3) = copySign b • signMatrixRect M (e 2) :=
      signMatrix_rows_proportional_of_xor M b (e 2) (e 3) (fun k => (hM k).2)
    have h := rank_add_two_le_of_copy_rows (signMatrixRect M) (copySign a) (copySign b)
      (e 0) (e 2) (e 1) (e 3)
      (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide))
      (he.ne (by decide)) (he.ne (by decide)) hrow hrow'
    simpa using h
  · have hrow : signMatrixRect M (e 2) = copySign a • signMatrixRect M (e 0) :=
      signMatrix_rows_proportional_of_xor M a (e 0) (e 2) (fun k => (hM k).1)
    have hrow' : signMatrixRect M (e 3) = copySign b • signMatrixRect M (e 1) :=
      signMatrix_rows_proportional_of_xor M b (e 1) (e 3) (fun k => (hM k).2)
    have h := rank_add_two_le_of_copy_rows (signMatrixRect M) (copySign a) (copySign b)
      (e 0) (e 1) (e 2) (e 3)
      (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide))
      (he.ne (by decide)) (he.ne (by decide)) hrow hrow'
    simpa using h
  · have hrow : signMatrixRect M (e 3) = copySign a • signMatrixRect M (e 0) :=
      signMatrix_rows_proportional_of_xor M a (e 0) (e 3) (fun k => (hM k).1)
    have hrow' : signMatrixRect M (e 2) = copySign b • signMatrixRect M (e 1) :=
      signMatrix_rows_proportional_of_xor M b (e 1) (e 2) (fun k => (hM k).2)
    have h := rank_add_two_le_of_copy_rows (signMatrixRect M) (copySign a) (copySign b)
      (e 0) (e 1) (e 3) (e 2)
      (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide))
      (he.ne (by decide)) (he.ne (by decide)) hrow hrow'
    simpa using h

/-- Every canonical level-two copy label really forces corank at least two. -/
theorem copy2_event_forces_rank_defect {n c : ℕ}
    (l : Copy2Label n) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (copy2Pattern l) M) : (signMatrixRect M).rank + 2 ≤ n := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · exact triple_event_forces_rank_defect s a b M hM
  · exact pair_event_forces_rank_defect s t a b M hM

end

end NearFair
