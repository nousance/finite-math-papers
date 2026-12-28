module

public import Review.ExpansionProof.PairFormulaGood
public import Review.ExpansionProof.CoarseWide

@[expose] public section

/-!
# Probability lost by retaining only the disjoint prescriptions

A rank failure of the retained block implies failure of a square within it.
The square gap and the elementary pair and zero-line bounds control this
event. The deleted column is then specified at cost at most (3/5)^m.
-/

noncomputable section
namespace FiniteMath.Boundary.Pairs

open Finset
open scoped Classical

variable {m n : ℕ} {ρ δ : ℝ}

def exception (ρ δ : ℝ) (n : ℕ) : ℝ :=
  prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x)

theorem prob_singular_le (h : Small ρ δ) (he : exception ρ δ n ≤ (3/5)^n) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n => ¬ full (mat x)) ≤
      5 * budget n := by
  refine (prob_mono h.hr h.hp h.hb ?_).trans
    ((prob_or_le h.hr h.hp h.hb
      (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x)
      (fun x => ¬ pairFree x)).trans ?_)
  · intro x hx
    exact or_iff_not_imp_right.mpr fun hn => ⟨hx, not_not.mp hn⟩
  · exact (add_le_add (he.trans (budget_pow n))
      (prob_not_pairFree h le_rfl (Nat.le_succ n) le_rfl (Nat.le_succ n))).trans_eq (by ring)

theorem prob_wide_le (h : Small ρ δ) (he : exception ρ δ n ≤ (3/5)^n)
    (hm : n ≤ m) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n m => ¬ full (mat x)) ≤
      5 * budget n :=
  (wide_failure_le_square hm h.hr h.hp h.hb (pos_neg_sum ρ δ)).trans
    (prob_singular_le h he)

theorem prob_not_regular (h : Small ρ δ) (he : exception ρ δ n ≤ (3/5)^n)
    (hm : n ≤ m) (hm' : m ≤ n+1) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => ¬ regular x) ≤ 9 * budget n := by
  unfold regular
  rw [prob_congr (fun x => not_and_or (a := full (mat (transpose x))) (b := pairFree x))]
  refine (prob_or_le h.hr h.hp h.hb _ _).trans ?_
  rw [prob_transpose (fun x => ¬ full (mat x))]
  exact (add_le_add (prob_wide_le h he hm)
    (prob_not_pairFree h hm hm' le_rfl (Nat.le_succ n))).trans_eq (by ring)

theorem prob_hasGood_eq (ρ δ : ℝ) (m n : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (hasGood (m := m) (l := n)) =
      ∑ a : Prescription (n+1), prob ρ (pos ρ δ) (neg ρ δ) (good (m := m) a) := by
  unfold prob
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : hasGood x
  · rw [ite_eq_left hx]
    obtain ⟨a, ha⟩ := hx
    rw [Fintype.sum_eq_single a, ite_eq_left ha]
    exact fun b hb => ite_eq_right fun h => hb (good_unique h ha.1)
  · rw [ite_eq_right hx]
    exact (sum_eq_zero (fun a _ => ite_eq_right fun ha => hx ⟨a, ha⟩)).symm

/-- A common error bound for one side, at size n × (n+1) or (n+1) × (n+1). -/
def loss (n : ℕ) : ℝ := 9 * ((n : ℝ)+1)^4 * (9/25 : ℝ)^n

theorem main_le_prob_add_loss (h : Small ρ δ) (he : exception ρ δ n ≤ (3/5)^n)
    (hm : n ≤ m) (hm' : m ≤ n+1) :
    main ρ δ m (n+1) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (hasGood (m := m) (l := n)) + loss n := by
  let D := (3/5 : ℝ)^n * (9 * budget n)
  have hd : 0 ≤ D := mul_nonneg (by positivity) (mul_nonneg (by norm_num) (budget_nonneg n))
  have hb (a : Prescription (n+1)) :
      prob ρ (pos ρ δ) (neg ρ δ) (hit (m := m) a) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (good (m := m) a) + D := by
    let F := fun x : Sample m (n+1) => hit a x ∧ ¬ regular (dropCol a.1.val.1 x)
    refine (prob_mono h.hr h.hp h.hb ?_).trans
      ((prob_or_le h.hr h.hp h.hb (good a) F).trans (add_le_add le_rfl ?_))
    · intro x hx
      by_cases hy : regular (dropCol a.1.val.1 x)
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
    · exact (prob_hit_drop h a (fun y => ¬ regular y)).trans
        (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
          (prob_not_regular h he hm hm') (prob_nonneg h.hr h.hp h.hb _) (by positivity))
  rw [← sum_prob_hit, prob_hasGood_eq]
  refine (sum_le_sum (s := univ) (fun a _ => hb a)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (card_prescription_le _) hd).trans_eq ?_)
  unfold D budget loss
  rw [show (9/25 : ℝ) = (3/5) * (3/5) by norm_num, mul_pow, Nat.cast_add, Nat.cast_one]
  ring

end FiniteMath.Boundary.Pairs
end
