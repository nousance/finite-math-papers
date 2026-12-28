module

public import Review.ExpansionProof.PairFormulaMass

@[expose] public section

/-! # Union bounds for pairs and zero lines -/

noncomputable section
namespace FiniteMath.Boundary.Pairs

open Finset
open scoped Classical

variable {m l n : ℕ} {ρ δ : ℝ}

theorem prob_colPair_le_main (h : Small ρ δ) (m l : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (hasColPair (m := m) (l := l)) ≤ main ρ δ m l := by
  rw [← sum_prob_hit]
  exact (prob_congr hasColPair_iff).trans_le (prob_exists_le h.hr h.hp h.hb hit)

theorem main_le (h : Small ρ δ) (m l : ℕ) :
    main ρ δ m l ≤ (l : ℝ)^2 * (3/5 : ℝ)^m := by
  rw [← sum_prob_hit]
  calc
    _ ≤ ∑ _ : Prescription l, (3/5 : ℝ)^m := by
      refine sum_le_sum fun a _ => ?_
      cases l with
      | zero => exact Fin.elim0 a.1.val.1
      | succ l =>
        simpa only [and_true, prob_true (pos_neg_sum ρ δ), mul_one] using
          prob_hit_drop (m := m) h a (fun _ => True)
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_prescription_le l) (by positivity)

def zeroCol (x : Sample m l) : Prop := ∃ i, vector (x i) = 0

theorem prob_zero_at (ρ δ : ℝ) (i : Fin l) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => vector (x i) = 0) = ρ^m := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ l =>
    have hz (y : Word m) : vector y = 0 ↔ y = 0 := by
      have h : vector (0 : Word m) = 0 := rfl
      rw [← h, vector_injective.eq_iff]
    rw [prob_splitCol i (fun _ z => vector z = 0)]
    simp only [hz, Fintype.sum_ite_eq', ← sum_mul, weight_sum (pos_neg_sum ρ δ), one_mul]
    change (∏ _ : Fin m, ρ) = _
    simp

theorem prob_zeroCol (h : Small ρ δ) (m l : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (zeroCol (m := m) (l := l)) ≤ (l : ℝ) * ρ^m := by
  refine (prob_exists_le h.hr h.hp h.hb (fun i x => vector (x i) = 0)).trans_eq ?_
  simp only [prob_zero_at, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem not_colsPairFree (x : Sample m l) :
    ¬ colsPairFree x ↔ zeroCol x ∨ hasColPair x := by
  unfold colsPairFree zeroCol hasColPair
  rw [not_and_or]
  simp only [not_forall, not_ne_iff, exists_prop, not_and_or]

theorem not_pairFree (x : Sample m l) :
    ¬ pairFree x ↔ (zeroCol x ∨ hasColPair x) ∨
      (zeroCol (transpose x) ∨ hasColPair (transpose x)) := by
  change ¬(colsPairFree x ∧ colsPairFree (transpose x)) ↔ _
  rw [not_and_or, not_colsPairFree, not_colsPairFree]

/-- All rectangles in the estimate have both dimensions in the interval
from n to n+1. -/
def budget (n : ℕ) : ℝ := ((n : ℝ)+1)^2 * (3/5 : ℝ)^n

theorem budget_nonneg (n : ℕ) : 0 ≤ budget n := by unfold budget; positivity

theorem budget_pow (n : ℕ) : (3/5 : ℝ)^n ≤ budget n := by
  exact le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem main_le_budget (h : Small ρ δ) (hm : n ≤ m) (hl : l ≤ n+1) :
    main ρ δ m l ≤ budget n := by
  have hl' : (l : ℝ) ≤ n+1 := by exact_mod_cast hl
  refine (main_le h m l).trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hl' _)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity) (by positivity)

theorem prob_side_le (h : Small ρ δ) (hm : n ≤ m) (hl : l ≤ n+1) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => zeroCol x ∨ hasColPair x) ≤
      2 * budget n := by
  rw [two_mul]
  refine (prob_or_le h.hr h.hp h.hb _ _).trans (add_le_add ?_
    ((prob_colPair_le_main h m l).trans (main_le_budget h hm hl)))
  have hl' : (l : ℝ) ≤ n+1 := by exact_mod_cast hl
  have hs : (l : ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hρ : ρ^m ≤ (3/5 : ℝ)^n :=
    (pow_le_pow_left₀ h.hr (show ρ ≤ 3/5 by linarith [h.hz]) m).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
  exact (prob_zeroCol h m l).trans
    (mul_le_mul hs hρ (pow_nonneg h.hr m) (sq_nonneg _))

theorem prob_not_pairFree (h : Small ρ δ)
    (hm : n ≤ m) (hm' : m ≤ n+1) (hl : n ≤ l) (hl' : l ≤ n+1) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => ¬ pairFree x) ≤ 4 * budget n := by
  rw [prob_congr not_pairFree]
  refine (prob_or_le h.hr h.hp h.hb _ _).trans ?_
  rw [prob_transpose (fun x => zeroCol x ∨ hasColPair x)]
  exact (add_le_add (prob_side_le h hm hl') (prob_side_le h hl hm')).trans_eq (by ring)

end FiniteMath.Boundary.Pairs
end
