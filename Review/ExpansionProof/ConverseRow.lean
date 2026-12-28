module

public import Review.ExpansionProof.ConverseAtomDefs
public import Review.ExpansionProof.ConverseXie
public import Review.ExpansionProof.ExpansionMissed
public import Review.ExpansionProof.SquareCompress

@[expose] public section

/-! # A single redundant row and its independent test -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Finset FiniteMath.Review
open scoped Classical

variable {m n : ℕ} {α ν d : ℝ}

def rowHit (α ν : ℝ) (y : Sample m n) (z : Word n) : Prop :=
  hasExtra (realMat y) ∧
  (∃ u, ExpansionProjection.incompressible α ν u ∧ normal (transpose y) u) ∧
  ∀ u, normal (transpose y) u → (∑ j, (vector z j : ℝ) * u j) = 0

/-- The union runs over fixed positions. Existence of one such position
is enough. No lower bound on the rank of the square is needed. -/
theorem row_cover (α ν : ℝ) (x : Sample (m+1) (m+1)) (hw : weight 0 (1/2) (1/2) x ≠ 0)
    (h : ¬ full (mat x) ∧ pairFree x) :
    Square.leftCompressed α ν (transpose x) ∨
      ∃ i, rowHit (min α (1/4)) (min ν (1/2)) (dropRow i x) (transpose x i) := by
  by_cases hc : Square.leftCompressed α ν (transpose x)
  · exact Or.inl hc
  right
  have hs := mt (full_iff_full_transpose x).mpr h.1
  obtain ⟨u, hu, hnu⟩ := (not_full_iff_exists_normal x).mp h.1
  obtain ⟨v, hv, hnv⟩ := (not_full_iff_exists_normal (transpose x)).mp hs
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hz
    simp [hz] at hu
  have hv' : ExpansionProjection.incompressible α ν v := by
    by_contra hcomp
    apply hc
    refine ⟨hs, ⟨h.2.2, h.2.1⟩, v, hv, hcomp, ?_⟩
    rw [show (fun j => ∑ i, (vector (transpose x j) i : ℝ) * v i) = 0 from funext hnv,
      WithLp.toLp_zero]
    exact Submodule.zero_mem _
  refine ⟨i, extra_of_drop hw h.2 u i hnu hi, ⟨v, ⟨hv, ?_⟩, fun j => hnv (i.succAbove j)⟩,
    fun w hn => normal_transpose_of_dropRow x u i hnu hi w hn i⟩
  intro y hy
  exact lt_of_le_of_lt (min_le_left _ _) (hv'.2 y
    (hy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))

/-- Condition on the retained rows. An incompressible normal of those
rows can be chosen before testing the independent row. -/
theorem conditional_row (hd : 0 ≤ d) (α ν : ℝ) (y : Sample m n) :
    (∑ z, if rowHit α ν y z then colMass 0 (1/2) (1/2) z else 0) ≤
      (if polyBad α ν d ⊥ (transpose y) then 1 else 0) +
      (if hasExtra (realMat y) then 1 else 0) * d := by
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  by_cases hb : polyBad α ν d ⊥ (transpose y)
  · rw [ite_eq_left hb]
    refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
    refine le_trans ?_ (colMass_sum (by norm_num : (0:ℝ)+1/2+1/2 = 1) n).le
    exact sum_le_sum fun z _ => by split <;> [exact le_rfl; exact colMass_nonneg le_rfl hp hp _]
  rw [ite_eq_right hb, zero_add]
  by_cases he : ∃ z, rowHit α ν y z
  · obtain ⟨_, hE, ⟨u, hu, hn⟩, _⟩ := he
    rw [ite_eq_left hE, one_mul]
    have hatom : ExpansionInput.freshAtom 0 0 u 0 ≤ d := by
      by_contra! hlarge
      refine hb ⟨u, hu, ?_, 0, hlarge⟩
      rw [show (fun j => ∑ i, (vector (transpose y j) i : ℝ) * u i) = 0 from funext hn,
        WithLp.toLp_zero]
      exact Submodule.zero_mem _
    rw [← Input_atom, show pos 0 0 = 1/2 by simp [pos],
      show neg 0 0 = 1/2 by simp [neg]] at hatom
    refine le_trans ?_ hatom
    refine sum_le_sum fun z _ => ?_
    by_cases hz : rowHit α ν y z
    · rw [ite_eq_left hz, ite_eq_left (hz.2.2 u hn)]
    · rw [ite_eq_right hz]
      split
      · exact colMass_nonneg le_rfl hp hp _
      · exact le_rfl
  · push Not at he
    simp only [he, ite_false, sum_const_zero]
    split <;> positivity

theorem row_hit_le (hd : 0 ≤ d) (α ν : ℝ) (i : Fin (m+1)) :
    prob 0 (1/2) (1/2) (fun x : Sample (m+1) (m+1) =>
      rowHit α ν (dropRow i x) (transpose x i)) ≤
        prob 0 (1/2) (1/2) (polyBad (m := m+1) (l := m) α ν d ⊥) + extraProb (m+1) * d := by
  rw [prob_splitRow i (rowHit α ν)]
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (conditional_row hd α ν y) (weight_nonneg le_rfl hp hp _)).trans_eq ?_
  rw [← prob_transpose (polyBad (m := m+1) (l := m) α ν d ⊥)]
  rw [extraProb, Nat.add_sub_cancel]
  simp only [prob_eq_sum, mul_add, ← mul_assoc,
    sum_add_distrib, sum_mul]

/-- A finite estimate separating compression, the unconditional atom
exception, and the cost of a new sign in the retained span. -/
theorem sigma_row_bound (hd : 0 ≤ d) (α ν : ℝ) (m : ℕ) :
    sigma (m+1) 0 0 ≤
      prob 0 (1/2) (1/2) (Square.leftCompressed (n := m+1) α ν) +
      ((m+1:ℕ):ℝ) * (prob 0 (1/2) (1/2)
        (polyBad (m := m+1) (l := m) (min α (1/4)) (min ν (1/2)) d ⊥) +
        extraProb (m+1) * d) := by
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  let E (i) (x : Sample (m+1) (m+1)) :=
    rowHit (min α (1/4)) (min ν (1/2)) (dropRow i x) (transpose x i)
  let C := Square.leftCompressed (n := m+1) α ν
  rw [sigma, show pos 0 0 = 1/2 by simp [pos], show neg 0 0 = 1/2 by simp [neg]]
  refine (Expansion.prob_mono_ne le_rfl hp hp (row_cover α ν)).trans ?_
  refine (prob_or_le le_rfl hp hp (fun x => C (transpose x)) _).trans ?_
  rw [prob_transpose C]
  refine add_le_add le_rfl ?_
  refine (prob_exists_le le_rfl hp hp E).trans ?_
  refine (sum_le_sum fun i _ => row_hit_le hd _ _ i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end FiniteMath.Boundary.Converse
end
