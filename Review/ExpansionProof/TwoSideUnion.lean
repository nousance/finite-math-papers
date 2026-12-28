module

public import Review.ExpansionProof.FreshStrips
public import Review.ExpansionProof.Span

@[expose] public section

/-! # Summing over the spanning squares of a rectangular sample -/

noncomputable section
namespace FiniteMath.Boundary.TwoSide

open Finset
open scoped Classical

variable {m l t s a b : ℕ} {ρ δ d β γ : ℝ}

/-- This finite version keeps the square and atom errors separate. The
binomial factors count choices of labels for the spanning rows and columns.
The exponents of d count the independent tests on their two strips. -/
theorem unbordered_union_le (hm : t+1 ≤ m) (hl : t+1 ≤ l) (hs : 2 ≤ s)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d) :
    prob ρ (pos ρ δ) (neg ρ δ) (unbordered (m := m) (l := l) t s) ≤
      ((Nat.choose m (t+1) : ℝ) * Nat.choose l (t+1)) *
      (2 * prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := t+1) ρ δ d s) +
        prob ρ (pos ρ δ) (neg ρ δ)
          (fun Y : Sample (t+1) (t+1) => ¬ full (mat Y) ∧ pairFree Y) *
          d ^ ((m - (t+1)) + (l - (t+1)))) := by
  let S := powersetCard (t+1) (univ : Finset (Fin m)) ×ˢ
    powersetCard (t+1) (univ : Finset (Fin l))
  let P (p : Finset (Fin m) × Finset (Fin l)) (x : Sample m l) := twoSquare t s x p.1 p.2
  have hcover (x : Sample m l) (hx : unbordered t s x) : ∃ p ∈ S, P p x := by
    obtain ⟨I, J, h⟩ := exists_twoSquare hm hl hs x hx
    refine ⟨(I,J), ?_, h⟩
    obtain ⟨hi, hj, _⟩ := h
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hi⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hj⟩⟩
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hn hcover).trans ((prob_exists_mem_le hρ hp hn S P).trans ?_)
  have hS : (S.card : ℝ) = (Nat.choose m (t+1) : ℝ) * Nat.choose l (t+1) := by
    simp only [S, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
  rw [← hS, ← nsmul_eq_mul]
  refine sum_le_card_nsmul S _ _ ?_
  intro p h
  obtain ⟨hi, hj⟩ := mem_product.mp h
  exact twoSquare_le hρ hρ' hδ hd p.1 p.2 (mem_powersetCard.mp hi).2 (mem_powersetCard.mp hj).2

/-- For n = t+1 and k = (a-1)+(b-1), both exceptional probabilities can
be charged at the joint base γ βᵏ of the square and the fresh tests. -/
theorem unbordered_rates (ha : 0 < a) (hb : 0 < b) (hs : 2 ≤ s)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hβ : 0 ≤ β)
    (hbad : prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := t+1) ρ δ (β^(t+1)) s) ≤
      (γ * β^((a-1)+(b-1)))^(t+1))
    (hsq : prob ρ (pos ρ δ) (neg ρ δ)
      (fun Y : Sample (t+1) (t+1) => ¬ full (mat Y) ∧ pairFree Y) ≤ γ^(t+1)) :
    prob ρ (pos ρ δ) (neg ρ δ) (unbordered (m := t+a) (l := t+b) t s) ≤
      ((Nat.choose (t+a) (t+1) : ℝ) * Nat.choose (t+b) (t+1)) *
        (3 * (γ * β^((a-1)+(b-1)))^(t+1)) := by
  refine (unbordered_union_le (by omega) (by omega) hs hρ hρ' hδ (pow_nonneg hβ (t+1))).trans ?_
  rw [Nat.add_sub_add_left, Nat.add_sub_add_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left hbad (by norm_num))
    (mul_le_mul_of_nonneg_right hsq (by positivity))).trans_eq ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (t+1)]
  ring

end FiniteMath.Boundary.TwoSide
end
