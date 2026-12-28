module

public import Review.ExpansionProof.Border
public import Review.ExpansionProof.LargePrimeTest
public import Review.ExpansionProof.Law

@[expose] public section

/-! # Union over all stages of the nested square exposure -/

noncomputable section
namespace FiniteMath.Boundary.Large

open Finset
open scoped Classical Matrix

variable {m : ℕ} {r p b z B : ℝ}

private def badStage (z : ℝ) (k : Fin (m+1)) (x : Sample m (m+1)) : Prop :=
  m / 2 ≤ k.val ∧
    (missed z (lead (mat x) (Nat.le_of_lt_succ k.isLt)) (nextCol (mat x) (Nat.le_of_lt_succ k.isLt)) ∨
     ∃ h : k.val < m, missed z (lead (mat x) h.le)ᵀ (nextRow (mat x) h))

private lemma badStage_of_deficient (x : Sample m (m+1))
    (hx : ∃ q : ℕ, q.Prime ∧ z < (q : ℝ) ∧ deficient q (mat x)) :
    ∃ k, badStage z k x := by
  obtain ⟨q, hq, hqz, hd⟩ := hx
  by_contra hnone
  refine border_finish (mat x) q hq ?_ ?_ hd
  · intro j hj hjm hjd
    by_contra h
    exact hnone ⟨⟨j, Nat.lt_succ_of_le hjm⟩, hj, .inl ⟨q, hq, hqz, hjd, h⟩⟩
  · intro j hj hjm hjd
    by_contra h
    exact hnone ⟨⟨j, Nat.lt_succ_of_le hjm.le⟩, hj, .inr ⟨hjm, q, hq, hqz, hjd, h⟩⟩

/-- Any uniform bound on the single-stage tests gives a bound for the
rectangular matrix. Only a column is checked at the final stage. -/
theorem union_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hcol : ∀ j, m / 2 ≤ j → ∀ h : j ≤ m,
      prob r p b (fun x : Sample m (m+1) =>
        missed z (lead (mat x) h) (nextCol (mat x) h)) ≤ B)
    (hrow : ∀ j, m / 2 ≤ j → ∀ h : j < m,
      prob r p b (fun x : Sample m (m+1) =>
        missed z (lead (mat x) h.le)ᵀ (nextRow (mat x) h)) ≤ B) :
    prob r p b (fun x : Sample m (m+1) =>
      ∃ q : ℕ, q.Prime ∧ z < (q : ℝ) ∧ deficient q (mat x)) ≤ ((m : ℝ) + 1) * (B + B) := by
  have hstage (k : Fin (m+1)) : prob r p b (badStage z k) ≤ B + B := by
    by_cases hj : m / 2 ≤ k.val
    · have h := hcol k.val hj (Nat.le_of_lt_succ k.isLt)
      by_cases hjm : k.val < m
      · let E := fun x : Sample m (m+1) =>
          missed z (lead (mat x) hjm.le) (nextCol (mat x) hjm.le)
        let F := fun x : Sample m (m+1) =>
          missed z (lead (mat x) hjm.le)ᵀ (nextRow (mat x) hjm)
        refine le_trans ?_ ((prob_or_le hr hp hb E F).trans (add_le_add h (hrow _ hj hjm)))
        exact prob_mono hr hp hb fun _ hx => hx.2.imp_right fun ⟨_, h'⟩ => h'
      · refine le_trans ?_ (h.trans (le_add_of_nonneg_right hB))
        exact prob_mono hr hp hb fun _ hx => hx.2.resolve_right fun ⟨h', _⟩ => hjm h'
    · have hempty : badStage z k = fun _ => False := by
        funext x
        simp [badStage, hj]
      rw [hempty, prob_false]
      exact add_nonneg hB hB
  calc
    _ ≤ prob r p b (fun x : Sample m (m+1) => ∃ k, badStage z k x) :=
      prob_mono hr hp hb badStage_of_deficient
    _ ≤ ∑ k : Fin (m+1), prob r p b (badStage z k) := prob_exists_le hr hp hb (badStage z)
    _ ≤ (univ : Finset (Fin (m+1))).card • (B + B) :=
      sum_le_card_nsmul univ _ _ fun k _ => hstage k
    _ = _ := by rw [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

end FiniteMath.Boundary.Large
end
