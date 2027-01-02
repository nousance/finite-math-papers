module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.CorankFiniteProof.Upper
public import Review.CorankLowProof.Border

@[expose] public section

/-! # Counts at each rank without a size condition

Bounds for the number of zero-one matrices of each size and each real rank. The lower bound
counts the matrices whose nonzero rows, or nonzero columns, form exactly `j` classes independent
modulo two. It is exact up to rank two. The upper bound counts all matrices by their rank modulo
two. Matrices of signs reduce to matrices of bits with one row and one column fewer. -/

noncomputable section
namespace FiniteMath.Verification.CorankFinite

open Finset

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def bits (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 0 ∨ A i j = 1}

def signs (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 1 ∨ A i j = -1}

/-- Partitions of `x` lines and a distinguished zero into `j + 1` classes. -/
def s (x j : ℕ) : ℕ := Nat.stirlingSecond (x + 1) (j + 1)

/-- Independent lists of `j` vectors of length `x` modulo two. -/
def T (x j : ℕ) : ℕ := ∏ i ∈ range j, (2 ^ x - 2 ^ i)

/-- The lower bound. -/
def C (M N j : ℕ) : ℤ := s M j * T N j + s N j * T M j - s M j * s N j * T j j

/-- The number of zero-one matrices of real rank `j`. -/
def exactCount (M N j : ℕ) : ℕ := {A ∈ bits M N | A.rank = j}.ncard

/-- The number of zero-one matrices of real rank at most `j`. -/
def tailCount (M N j : ℕ) : ℕ := {A ∈ bits M N | A.rank ≤ j}.ncard

private theorem bits_count (M N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    {A ∈ bits M N | P A.rank}.ncard =
      #(univ.filter fun x : _root_.CorankFinite.Tab M N => P (_root_.CorankFinite.re x).rank) := by
  have e : {A ∈ bits M N | P A.rank} = _root_.CorankFinite.re ''
      (univ.filter fun x : _root_.CorankFinite.Tab M N => P (_root_.CorankFinite.re x).rank :
        Set (_root_.CorankFinite.Tab M N)) := by
    ext A
    constructor
    · rintro ⟨hA, hP⟩
      let x : _root_.CorankFinite.Tab M N := fun i k => if A i k = 0 then 0 else 1
      have hx : _root_.CorankFinite.re x = A := by
        ext i k
        change (((if A i k = 0 then 0 else 1 : ZMod 2)).val : ℝ) = A i k
        rcases hA i k with h | h <;> rw [h]
        · rw [ite_eq_left rfl, ZMod.val_zero, Nat.cast_zero]
        · rw [ite_eq_right one_ne_zero, show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one]
      exact ⟨x, by simpa [hx] using hP, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_root_.CorankFinite.re_or x, by simpa using hx⟩
  rw [e, Set.ncard_image_of_injective _ _root_.CorankFinite.re_inj]
  exact Set.ncard_coe_finset _

private theorem signs_count (M N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    {A ∈ signs (M + 1) (N + 1) | P A.rank}.ncard =
      2 ^ (M + N + 1) * {A ∈ bits M N | P (A.rank + 1)}.ncard := by
  have a := CorankExtra.bits_event M N fun ρ => P (ρ + 1)
  have b := CorankExtra.signs_event (M+1) (N+1) P
  have c := CorankLow.border_card M N P
  change {A ∈ bits M N | P (A.rank + 1)}.ncard = _ at a
  change {A ∈ signs (M+1) (N+1) | P A.rank}.ncard = _ at b
  rw [a, b, ← SignRectangle.words_card, mul_comm, ← c]
  unfold SignRectangle.words
  congr!

theorem lower (M N j : ℕ) : C M N j ≤ exactCount M N j := by
  unfold exactCount
  rw [bits_count M N fun ρ => ρ = j]
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (card_le_card (_root_.CorankFinite.union_sub M N j)))
  rw [_root_.CorankFinite.union_card, _root_.CorankFinite.Rw_card, _root_.CorankFinite.Cl_card,
    _root_.CorankFinite.inter_card]
  unfold C s T
  push_cast
  ring

theorem lower_exact (M N : ℕ) {j : ℕ} (hj : j ≤ 2) : (exactCount M N j : ℤ) = C M N j := by
  unfold exactCount
  rw [bits_count M N fun ρ => ρ = j, _root_.CorankFinite.exact_small hj,
    _root_.CorankFinite.union_card, _root_.CorankFinite.Rw_card, _root_.CorankFinite.Cl_card,
    _root_.CorankFinite.inter_card]
  unfold C s T
  push_cast
  ring

theorem upper (M N j : ℕ) :
    (tailCount M N j : ℝ) ≤ ∑ i ∈ range (j + 1), (T M i * T N i : ℝ) / T i i := by
  unfold tailCount
  rw [bits_count M N fun ρ => ρ ≤ j]
  exact _root_.CorankFinite.upper M N j

private theorem tail_sum (M N j : ℕ) : tailCount M N j = ∑ i ∈ range (j + 1), exactCount M N i := by
  unfold tailCount exactCount
  rw [bits_count M N fun ρ => ρ ≤ j]
  have e (i : ℕ) := bits_count M N fun ρ => ρ = i
  simp only [e]
  rw [card_eq_sum_card_fiberwise (f := fun x : _root_.CorankFinite.Tab M N =>
    (_root_.CorankFinite.re x).rank) (t := range (j + 1)) fun x hx =>
      mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hx).2))]
  refine sum_congr rfl fun i hi => ?_
  rw [filter_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  have := mem_range.1 hi
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem upper_exact (M N j : ℕ) :
    (exactCount M N j : ℝ) ≤ ∑ i ∈ range (j + 1), (T M i * T N i : ℝ) / T i i -
      ∑ i ∈ range j, (C M N i : ℝ) := by
  have u := upper M N j
  have l : ∑ i ∈ range j, (C M N i : ℝ) ≤ ∑ i ∈ range j, (exactCount M N i : ℝ) :=
    sum_le_sum fun i _ => by exact_mod_cast lower M N i
  have t := tail_sum M N j
  have t' : (tailCount M N j : ℝ) = ∑ i ∈ range j, (exactCount M N i : ℝ) + exactCount M N j := by
    rw [t, sum_range_succ]; push_cast; rfl
  linarith

/-- The reduction from signs to bits. -/
theorem signs_to_bits (M N j : ℕ) :
    {A ∈ signs (M + 1) (N + 1) | A.rank = j + 1}.ncard = 2 ^ (M + N + 1) * exactCount M N j ∧
    {A ∈ signs (M + 1) (N + 1) | A.rank ≤ j + 1}.ncard = 2 ^ (M + N + 1) * tailCount M N j := by
  constructor
  · rw [signs_count M N fun ρ => ρ = j + 1]
    simp only [Nat.add_right_cancel_iff]
    rfl
  · rw [signs_count M N fun ρ => ρ ≤ j + 1]
    simp only [Nat.add_le_add_iff_right]
    rfl

/-- A square of signs of order seven has rank at most three with this probability. -/
theorem seven : ({A ∈ signs 7 7 | A.rank ≤ 3}.ncard : ℝ) / (signs 7 7).ncard =
    28309 / 1073741824 := by
  have a := (signs_to_bits 6 6 2).2
  have b : (signs 7 7).ncard = 2 ^ (7 * 7) := CorankExtra.signs_card 7 7
  have t := tail_sum 6 6 2
  rw [sum_range_succ, sum_range_succ, sum_range_succ, range_zero, sum_empty] at t
  have e0 := lower_exact 6 6 (j := 0) (by norm_num)
  have e1 := lower_exact 6 6 (j := 1) (by norm_num)
  have e2 := lower_exact 6 6 (j := 2) (by norm_num)
  have c0 : C 6 6 0 = 1 := by decide
  have c1 : C 6 6 1 = 3969 := by decide
  have c2 : C 6 6 2 = 1807806 := by decide
  have tt : tailCount 6 6 2 = 1811776 := by omega
  rw [tt] at a
  change {A ∈ signs 7 7 | A.rank ≤ 3}.ncard = _ at a
  rw [a, b]
  norm_num

#print axioms lower
#print axioms lower_exact
#print axioms upper
#print axioms upper_exact
#print axioms signs_to_bits
#print axioms seven

end FiniteMath.Verification.CorankFinite
