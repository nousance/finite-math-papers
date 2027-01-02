module

public import Review.CorankFiniteProof.Partition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Independence modulo two and over the reals -/

noncomputable section
namespace CorankFinite

open Finset Matrix
open scoped Classical

variable {M N j n : ℕ}

/-- The zero-one matrix of a table modulo two. -/
def re {I J : Type} (x : I → J → ZMod 2) : Matrix I J ℝ := Matrix.of fun i k => ((x i k).val : ℝ)

theorem re_inj {I J : Type} : Function.Injective (re : (I → J → ZMod 2) → Matrix I J ℝ) :=
  fun _ _ h => funext fun i => funext fun k =>
    ZMod.val_injective 2 (Nat.cast_injective (R := ℝ) (congrFun (congrFun h i) k))

theorem val_or (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem re_or {I J : Type} (x : I → J → ZMod 2) (i : I) (k : J) : re x i k = 0 ∨ re x i k = 1 := by
  change ((x i k).val : ℝ) = 0 ∨ ((x i k).val : ℝ) = 1
  rcases val_or (x i k) with h | h
  · left; rw [h, ZMod.val_zero, Nat.cast_zero]
  · right; rw [h, show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one]

/-- The independent lists. -/
def LIs (n j : ℕ) : Finset (Tab j n) := univ.filter fun V => LinearIndependent (ZMod 2) V

theorem mem_LIs {V : Tab j n} : V ∈ LIs n j ↔ LinearIndependent (ZMod 2) V := by simp [LIs]

theorem LIs_card (n j : ℕ) : #(LIs n j) = ∏ i ∈ range j, (2^n - 2^i) := by
  by_cases h : j ≤ n
  · have := card_linearIndependent (K := ZMod 2) (V := Fin n → ZMod 2) (k := j) (by simpa using h)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ZMod.card] at this
    rw [← Fin.prod_univ_eq_prod_range (fun i => 2^n - 2^i), ← this, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  · have z : ∏ i ∈ range j, (2^n - 2^i) = 0 :=
      prod_eq_zero (mem_range.2 (not_le.1 h)) (Nat.sub_self (2^n))
    rw [z, card_eq_zero]
    refine eq_empty_of_forall_notMem fun V hV => h ?_
    have := (mem_LIs.1 hV).fintype_card_le_finrank
    simpa using this

theorem li_rank {K : Type} [Field K] {V : Fin j → Fin n → K} :
    LinearIndependent K V ↔ (Matrix.of V).rank = j := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin, eq_comm,
    ← Matrix.finrank_span_range_row]
  rfl

theorem right_inverse {K : Type} [Field K] {V : Fin j → Fin n → K} (h : LinearIndependent K V) :
    ∃ B : Matrix (Fin n) (Fin j) K, Matrix.of V * B = 1 := by
  rw [← Matrix.mulVec_surjective_iff_exists_right_inverse,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact li_rank.1 h

/-- An odd minor is not zero. -/
theorem real_li {V : Tab j n} (h : LinearIndependent (ZMod 2) V) : LinearIndependent ℝ (re V) := by
  obtain ⟨B, hB⟩ := right_inverse h
  let A' : Matrix (Fin j) (Fin n) ℤ := Matrix.of fun i k => ((V i k).val : ℤ)
  let B' : Matrix (Fin n) (Fin j) ℤ := Matrix.of fun i k => ((B i k).val : ℤ)
  have hA : A'.map (Int.castRingHom (ZMod 2)) = Matrix.of V := by
    ext i k; simp [A']
  have hB' : B'.map (Int.castRingHom (ZMod 2)) = B := by
    ext i k; simp [B']
  have d : (A' * B').det ≠ 0 := by
    intro z
    have := (Int.castRingHom (ZMod 2)).map_det (A' * B')
    rw [z, map_zero, RingHom.mapMatrix_apply, Matrix.map_mul, hA, hB', hB, det_one] at this
    exact zero_ne_one this
  have hR : A'.map (Int.castRingHom ℝ) = re V := by
    ext i k; simp [A', re]
  have dR : (re V * B'.map (Int.castRingHom ℝ)).det ≠ 0 := by
    rw [← hR, ← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using d
  have rk : (re V).rank = j := by
    refine le_antisymm (by simpa using (re V).rank_le_card_height) ?_
    have := Matrix.rank_mul_le_left (re V) (B'.map (Int.castRingHom ℝ))
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 dR)),
      Fintype.card_fin] at this
    exact this
  exact li_rank.2 rk

theorem mod_le (x : Tab M N) : (Matrix.of x).rank ≤ (re x).rank := by
  obtain ⟨f, mem, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) (Set.range x)
  have h := real_li li
  have c := finrank_span_eq_card h
  rw [Fintype.card_fin] at c
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
  refine le_trans (le_of_eq c.symm) (Submodule.finrank_mono (Submodule.span_le.2 ?_))
  rintro _ ⟨a, rfl⟩
  obtain ⟨i, hi⟩ := mem a
  refine Submodule.subset_span ⟨i, ?_⟩
  funext k
  change ((x i k).val : ℝ) = ((f a k).val : ℝ)
  rw [hi]

end CorankFinite
