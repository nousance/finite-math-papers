module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

/-!
# Two sharp examples without a search over matrices

Bits of the natural numbers below represent subsets of at most seven
coordinates. Both sides contain every singleton and no repeated or
empty set. Cross intersections have at most one element. Pairing the
incidence vectors therefore gives distinct nonzero binary rows and
columns and a real factorization of the required width.
-/

noncomputable section
namespace SignProjection.Small

private def bit (x j : ℕ) : ℝ := if x.testBit j then 1 else 0

private def entry (d x y : ℕ) : ℝ :=
  ∑ j : Fin d, bit (x &&& y) j

private lemma bit_mul (x y j : ℕ) : bit (x &&& y) j = bit x j * bit y j := by
  unfold bit
  rw [Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> simp

private lemma axis (d : ℕ) (j : Fin d) (x : ℕ) :
    entry d x (2^j.val) = bit x j := by
  unfold entry
  rw [Finset.sum_eq_single j]
  · simp [bit]
  · intro i _ hij
    have ne : j.val ≠ i.val := fun e => hij (Fin.ext e.symm)
    simp [bit, ne]
  · simp

private lemma recover {x y d : ℕ} (smallx : x < 2^d) (smally : y < 2^d)
    (same : ∀ j : Fin d, entry d x (2^j.val) = entry d y (2^j.val)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have value := same ⟨i,hi⟩
    rw [axis, axis] at value
    change bit x i = bit y i at value
    unfold bit at value
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  · have cmp : 2^d ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (smallx.trans_le cmp), Nat.testBit_lt_two_pow (smally.trans_le cmp)]

private lemma binary {x y d : ℕ} (ok : x &&& y = 0 ∨ ∃ j : Fin d, x &&& y = 2^j.val) :
    entry d x y = 0 ∨ entry d x y = 1 := by
  rcases ok with zero | ⟨j,one⟩
  · left
    simp [entry, zero, bit]
  · right
    unfold entry
    rw [one, Finset.sum_eq_single j]
    · simp [bit]
    · intro i _ hij
      have ne : j.val ≠ i.val := fun e => hij (Fin.ext e.symm)
      simp [bit, ne]
    · simp

private def coded {a : ℕ} (d : ℕ) (R : Fin a → ℕ) :=
  (∀ i, 0 < R i ∧ R i < 2^d) ∧
  (∀ i i', R i = R i' → i = i') ∧
  (∀ j : Fin d, ∃ i, R i = 2^j.val)

private lemma read_rows {a b d : ℕ} {R : Fin a → ℕ} {C : Fin b → ℕ}
    (rs : coded d R) (cs : coded d C) (f : Fin a → Fin b → ℝ)
    (rule : ∀ i j, f i j = entry d (R i) (C j)) :
    Function.Injective f ∧ ∀ i, f i ≠ 0 := by
  constructor
  · intro i j eq
    apply rs.2.1
    apply recover (rs.1 i).2 (rs.1 j).2
    intro t
    obtain ⟨s,h⟩ := cs.2.2 t
    have := congrFun eq s
    rwa [rule,rule,h] at this
  · intro i zero
    apply (rs.1 i).1.ne'
    apply recover (rs.1 i).2 (show 0 < 2^d from Nat.two_pow_pos d)
    intro t
    obtain ⟨s,h⟩ := cs.2.2 t
    have := congrFun zero s
    rw [rule,h] at this
    simpa [axis,bit] using this

private lemma construct {a b d : ℕ} (R : Fin a → ℕ) (C : Fin b → ℕ)
    (rs : coded d R) (cs : coded d C)
    (ok : ∀ i j, R i &&& C j = 0 ∨ ∃ t : Fin d, R i &&& C j = 2^t.val) :
    ∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = d ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0) := by
  let M : Matrix (Fin a) (Fin b) ℝ := Matrix.of fun i j => entry d (R i) (C j)
  obtain ⟨ri,rnz⟩ := read_rows rs cs M.row (fun _ _ => rfl)
  obtain ⟨ci,cnz⟩ := read_rows cs rs M.col (by
    intro i j
    change entry d (R j) (C i) = _
    simp only [entry, Nat.and_comm])
  refine ⟨M, le_antisymm ?_ ?_, (fun i j => binary (ok i j)), ri, ci, rnz, cnz⟩
  · let A : Matrix (Fin a) (Fin d) ℝ := Matrix.of fun i t => bit (R i) t
    let B : Matrix (Fin d) (Fin b) ℝ := Matrix.of fun t j => bit (C j) t
    have fac : M = A * B := by
      ext i j
      simp only [M, A, B, Matrix.of_apply, Matrix.mul_apply, entry, bit_mul]
    rw [fac]
    simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  · choose r hr using rs.2.2
    choose c hc using cs.2.2
    have sub : M.submatrix r c = 1 := by
      ext i j
      change entry d (R (r i)) (C (c j)) = _
      rw [hr,hc,axis,Matrix.one_apply]
      simp [bit, Fin.ext_iff, Nat.testBit_two_pow]
    have h := M.rank_submatrix_le r c
    rwa [sub, Matrix.rank_one, Fintype.card_fin] at h

/-- All nonempty subsets of four coordinates, plus two isolated points. -/
private def r6 (i : Fin 17) : ℕ :=
  if i.val < 15 then i.val + 1 else 16 * (i.val - 14)

private def c6 (j : Fin 19) : ℕ :=
  let v := j.val + 1
  let k := v / 4
  (if k = 0 then 0 else 2^(k-1)) + 16 * (v%4)

/-- The first two coordinates are mutually exclusive. The next three
are unrestricted. The last two are isolated points. -/
private def r7 (i : Fin 25) : ℕ :=
  let v := i.val + 1
  if v < 24 then v/8 + 4*(v%8) else 32*(v-23)

private def c7 (j : Fin 27) : ℕ :=
  let v := j.val + 1
  let k := v / 4
  (if k < 4 then k else 2^(k-2)) + 32 * (v%4)

set_option maxHeartbeats 1600000 in
/-- Sharpness at rank six. -/
public theorem exampleSix :
    ∃ M : Matrix (Fin 17) (Fin 19) ℝ, M.rank = 6 ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0) := by
  apply construct r6 c6
  · unfold coded; decide +kernel
  · unfold coded; decide +kernel
  · decide +kernel

set_option maxHeartbeats 1600000 in
/-- Sharpness at rank seven, with the row and column orders of Figure A.1. -/
public theorem exampleSeven :
    ∃ M : Matrix (Fin 25) (Fin 27) ℝ, M.rank = 7 ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0) := by
  apply construct r7 c7
  · unfold coded; decide +kernel
  · unfold coded; decide +kernel
  · decide +kernel

end SignProjection.Small
