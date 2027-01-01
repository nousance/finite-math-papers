module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Deterministic lemmas for the weighted clique argument in
How a dense random graph loses rank, Sections 3 and 4.

The coefficients x of a column in the clique basis have sum one.
Their contacts with the clique are 1 - x. The diagonal is zero.
The graph counting and probability estimates are separate.
-/

namespace CliqueWeights

open Finset

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def Coordinate (x : I → ℝ) : Prop :=
  ∃ j : I, ∀ i, x i = if i = j then 1 else 0

omit [DecidableEq I] in
theorem zero_diagonal (x : I → ℝ) (mass : ∑ i, x i = 1) :
    (∑ i, x i * (1 - x i)) = 0 ↔ (∑ i, x i ^ 2) = 1 := by
  simp_rw [mul_sub, mul_one, ← sq]
  rw [sum_sub_distrib, mass]
  constructor <;> intro h <;> linarith

/-- The endpoint hypothesis forces a repeated column. -/
theorem endpoint (x : I → ℝ) (mass : ∑ i, x i = 1)
    (diag : ∑ i, x i * (1 - x i) = 0) (top : ∀ i, 1 - x i ≤ 1) :
    Coordinate x := by
  have pos (i : I) : 0 ≤ x i := by linarith [top i]
  have small (i : I) : x i ≤ 1 :=
    (single_le_sum (fun j _ => pos j) (mem_univ i)).trans_eq mass
  have dichotomy (i : I) : x i = 0 ∨ x i = 1 := by
    have aux := single_le_sum (s := univ)
      (f := fun j => x j * (1 - x j))
      (fun j _ => mul_nonneg (pos j) (sub_nonneg.mpr (small j))) (mem_univ i)
    have eq : x i * (1 - x i) = 0 :=
      le_antisymm (aux.trans_eq diag) (mul_nonneg (pos i) (sub_nonneg.mpr (small i)))
    rcases mul_eq_zero.mp eq with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    have hzero : ∀ i, x i = 0 := fun i => by
      by_contra hi
      exact h ⟨i, hi⟩
    simp [hzero] at mass
  have one : x j = 1 := (dichotomy j).resolve_left hj
  refine ⟨j, fun i => ?_⟩
  split
  · next he => rw [he, one]
  · next he =>
      have rest : ∑ z ∈ univ.erase j, x z = 0 := by
        linarith only [sum_erase_add _ x (mem_univ j), mass, one]
      exact le_antisymm ((single_le_sum (fun z _ => pos z)
        (mem_erase.mpr ⟨he, mem_univ i⟩)).trans_eq rest) (pos i)

omit [DecidableEq I] in
/-- The support test needs only boundedly many nonzero coefficients
when ξ separates 1 from the remaining letters. -/
theorem support_bound (x : I → ℝ) (square : ∑ i, x i ^ 2 = 1)
    (ξ : ℝ) (sep : ∀ i, x i ≠ 0 → ξ^2 ≤ x i^2) :
    ((univ.filter (fun i => x i ≠ 0)).card : ℝ) * ξ^2 ≤ 1 := by
  let A := univ.filter (fun i => x i ≠ 0)
  calc
    _ = ∑ _i ∈ A, ξ^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, x i^2 := sum_le_sum fun i hi => sep i (mem_filter.mp hi).2
    _ ≤ ∑ i, x i^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => sq_nonneg _
    _ = 1 := square

inductive Row (I : Type*)
  | basis (i : I)
  | added
  | outside

def basisEntry (x : I → ℝ) (j : I) : Row I → ℝ
  | .basis i => if j = i then 0 else 1
  | .added => 1 - x j
  | .outside => 1

def addedEntry (x : I → ℝ) : Row I → ℝ
  | .basis i => 1 - x i
  | .added => 0
  | .outside => 1

/-- One test vector supplies the entire extra relation, including on the diagonal. -/
theorem inserted (x : I → ℝ) (mass : ∑ i, x i = 1)
    (square : ∑ i, x i ^ 2 = 1) (v : Row I) :
    ∑ j, x j * basisEntry x j v = addedEntry x v := by
  cases v with
  | outside => simpa [basisEntry, addedEntry] using mass
  | added => exact (zero_diagonal x mass).mpr square
  | basis i =>
      have eq (j : I) : x j * basisEntry x j (.basis i) =
          x j - (if j = i then x i else 0) := by
        by_cases h : j = i <;> simp [basisEntry, h]
      simp_rw [eq]
      rw [sum_sub_distrib, mass]
      simp [addedEntry]

omit [Fintype I] in
theorem distinct (x : I → ℝ) (h : ¬ Coordinate x) (i : I) :
    addedEntry x ≠ basisEntry x i := by
  intro same
  refine h ⟨i, fun j => ?_⟩
  have eq := congrFun same (.basis j)
  by_cases hj : j = i
  · subst j
    simp [basisEntry, addedEntry] at eq
    simpa using (show x i = 1 by linarith)
  · simp [basisEntry, addedEntry, Ne.symm hj] at eq
    simp [hj, show x j = 0 by linarith]

def witness (i : Fin 3) : ℝ := if i = 0 then -(1/3) else 2/3

theorem three_term_relation :
    (∑ i, witness i) = 1 ∧ (∑ i, witness i ^ 2) = 1 ∧
      (∀ i, 1 - witness i = 1/3 ∨ 1 - witness i = 4/3) ∧ ¬ Coordinate witness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ, witness]
  · norm_num [Fin.sum_univ_succ, witness]
  · intro i
    by_cases h : i = 0 <;> norm_num [witness, h]
  · rintro ⟨j, h⟩
    have he := h 0
    by_cases hj : (0 : Fin 3) = j
    · subst j
      norm_num [witness] at he
    · norm_num [hj, witness] at he

end

end CliqueWeights
