module

public import Review.ExpansionProof.LocalDefs

@[expose] public section

/-!
# A row predicted by a bounded set of labels

Fix the deleted position, the labels read by the rule, and its table on
ternary words. The retained matrix determines the whole predicted row.
The probability of this row and an event on the retained matrix is at most
the product of the largest word mass and the probability of the event.
-/

noncomputable section
namespace FiniteMath.Boundary.LocalProb

open Finset
open scoped Classical

variable {m l s : ℕ} {r p b q : ℝ}

theorem colMass_le_pow (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hq : ∀ a : Fin 3, ![r, p, b] a ≤ q) (z : Word l) :
    colMass r p b z ≤ q^l := by
  calc
    _ ≤ ∏ _ : Fin l, q :=
      prod_le_prod₀ (fun _ _ => entryMass_nonneg hr hp hb _) (fun _ _ => hq _)
    _ = _ := by simp

/-- A predictor may use the entire retained matrix. -/
theorem prob_predict_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hq : ∀ a : Fin 3, ![r, p, b] a ≤ q) (P : Sample m l → Prop)
    (i : Fin (m+1)) (g : Sample m l → Word l) :
    prob r p b (fun x => P (dropRow i x) ∧ transpose x i = g (dropRow i x)) ≤
      q^l * prob r p b P := by
  rw [prob_splitRow i (fun y z => P y ∧ z = g y), prob, mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : P y
  · simp only [hy, true_and, Fintype.sum_ite_eq', ite_true]
    rw [mul_comm (q^l)]
    exact mul_le_mul_of_nonneg_left (colMass_le_pow hr hp hb hq _) (weight_nonneg hr hp hb _)
  · simp [hy]

/-- There are at most `(m+1)^(s+1)` choices of the row and the labels,
and `3^(3^s)` tables of the predictor. -/
theorem prob_forecast_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hq : ∀ a : Fin 3, ![r, p, b] a ≤ q) (s : ℕ) (P : Sample m l → Prop) :
    prob r p b (fun x : Sample (m+1) l =>
      ∃ (i : Fin (m+1)) (w : Fin s → Fin (m+1)) (f : Word s → Fin 3),
        P (dropRow i x) ∧ transpose x i = forecast i w f (dropRow i x)) ≤
      ((m+1:ℕ) : ℝ)^(s+1) * 3^(3^s : ℕ) * (q^l * prob r p b P) := by
  let I := Fin (m+1) × (Fin s → Fin (m+1)) × (Word s → Fin 3)
  let E (u : I) (x : Sample (m+1) l) :=
    P (dropRow u.1 x) ∧ transpose x u.1 = forecast u.1 u.2.1 u.2.2 (dropRow u.1 x)
  calc
    _ ≤ prob r p b (fun x => ∃ u : I, E u x) := by
      apply prob_mono hr hp hb
      rintro x ⟨i, w, f, hx⟩
      exact ⟨(i, w, f), hx⟩
    _ ≤ ∑ u : I, prob r p b (E u) := prob_exists_le hr hp hb E
    _ ≤ ∑ _ : I, q^l * prob r p b P := by
      refine sum_le_sum fun u _ => ?_
      exact prob_predict_le hr hp hb hq P u.1 (forecast u.1 u.2.1 u.2.2)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, I, Word, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ]
      ring

end FiniteMath.Boundary.LocalProb
end
