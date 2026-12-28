module

public import Review.ExpansionProof.FrequencyColumn
public import Review.ExpansionProof.Law
public import Review.ExpansionProof.Mask

@[expose] public section

/-! # Conditional annihilation probability for a fixed modular row, (5.3) -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l k q : ℕ} {δ c₂ c₃ lam : ℝ} {v : Fin m → ℤ}

namespace Frequency

/-- At even modulus a Bézout identity for `v` forces an odd entry. -/
theorem exists_odd (he : Even q) (hp : primitive q v) : ∃ i, Odd (v i) := by
  obtain ⟨c, hc⟩ := hp
  have hd : (2 : ℤ) ∣ q := by exact_mod_cast even_iff_two_dvd.mp he
  have hsub := dvd_trans hd hc
  by_contra! hn
  have hs : (2 : ℤ) ∣ ∑ i, v i * c i :=
    dvd_sum fun i _ => dvd_mul_of_dvd_left (even_iff_two_dvd.mp (hn i)) _
  omega

/-- Every column at risk of an order-four contribution hides the *same*
chosen odd coordinate. Its row mask controls the total number of such columns. -/
theorem hiddenOdd_card_le {Z : Mask m l} (hl : 0 ≤ lam) (hmask : MaskGood lam Z)
    (hp : primitive q v) :
    ((univ.filter fun j => hiddenOdd q v (Z j)).card : ℝ) ≤ lam * m := by
  by_cases he : Even q
  · obtain ⟨i, hi⟩ := exists_odd he hp
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hmask.2 i)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2 i hi⟩
  · simp [hiddenOdd, he]
    positivity

private theorem maskedAtom_nonneg (hd : |δ| ≤ 1/4) (q : ℕ) (v : Fin m → ℤ) (z : MaskCol m) :
    0 ≤ maskedAtom δ q v z := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  refine sum_nonneg fun y _ => ?_
  split
  · exact colMass_nonneg le_rfl (by linarith) (by linarith) y
  · exact le_rfl

/-- The sharper odd-order version needs only the bound on the number
of masked entries in each column. -/
theorem admissible_bound_odd {Z : Mask m l} {A : ZMatrix m k} (ho : ¬Even q)
    (hcq : (q : ℝ) ≤ Real.exp (c₂*m)) (hd : |δ| ≤ 1/4) (hl3 : lam ≤ c₃)
    (hz : ∀ j, ((univ.filter fun i => Z j i = false).card : ℝ) ≤ lam * m)
    (hp : primitive q v) (hg : metricGood c₂ c₃ A) (hk : kills q v A) :
    prob 0 (1/2+δ) (1/2-δ) (fun x => kills q v (mat (masked Z x))) ≤
      ((1 + q * Real.exp (-(c₃/4*m))) / q) ^ l := by
  let _ : NeZero q := ⟨fun hq => ho (hq ▸ Even.zero)⟩
  rw [prob_masked_kills]
  refine (prod_le_prod₀ (fun i _ => maskedAtom_nonneg hd q v (Z i))
    (fun i _ => column_bound_odd ho hcq hd hl3 (hz i) hp hg hk)).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]

/-- The product estimate for a candidate that annihilates some good matrix.
Independence is applied only to the unconditioned auxiliary signs. -/
theorem admissible_bound {Z : Mask m l} {A : ZMatrix m k} (hq : 1 ≤ q)
    (hcq : (q : ℝ) ≤ Real.exp (c₂*m)) (hd : |δ| ≤ 1/4) (hl : 0 ≤ lam)
    (hl3 : lam ≤ c₃) (hmask : MaskGood lam Z) (hp : primitive q v)
    (hg : metricGood c₂ c₃ A) (hk : kills q v A) :
    prob 0 (1/2+δ) (1/2-δ) (fun x => kills q v (mat (masked Z x))) ≤
      ((if Even q then 2 else 1 : ℝ) / q) ^ l *
        Real.exp (lam*m*Real.log 2 + l*(2*|δ| + q*Real.exp (-(c₃/4*m)))) := by
  let _ : NeZero q := ⟨by omega⟩
  rw [prob_masked_kills]
  refine (prod_le_prod₀ (fun i _ => maskedAtom_nonneg hd q v (Z i))
    (fun i _ => column_bound hcq hd hl3 (hmask.1 i) hp hg hk)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
    sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
  · exact add_le_add_left (mul_le_mul_of_nonneg_right (hiddenOdd_card_le hl hmask hp)
      (Real.log_nonneg (by norm_num))) _
  · split <;> positivity

end Frequency

/-- Conditional estimate (5.3), with factor `1/q` for odd orders. First
restrict the deterministic candidates using the metric condition. Then
discard that condition before multiplying the column probabilities. -/
theorem frequency_bound {Z : Mask m (m+1)} (hq : 1 ≤ q)
    (hcq : (q : ℝ) ≤ Real.exp (c₂*m)) (hd : |δ| ≤ 1/4) (hl : 0 ≤ lam)
    (hl3 : lam ≤ c₃) (hmask : MaskGood lam Z) (hp : primitive q v) :
    prob 0 (1/2+δ) (1/2-δ) (fun x =>
      metricGood c₂ c₃ (mat (masked Z x)) ∧ kills q v (mat (masked Z x))) ≤
      ((if Even q then 2 else 1 : ℝ) / q) ^ (m+1) *
        Real.exp (lam*m*Real.log 2 + ((m : ℝ)+1)*(2*|δ| + q*Real.exp (-(c₃/4*m)))) := by
  by_cases hex : ∃ A : ZMatrix m (m+1), metricGood c₂ c₃ A ∧ kills q v A
  · obtain ⟨A, hg, hk⟩ := hex
    have hb := Frequency.admissible_bound hq hcq hd hl hl3 hmask hp hg hk
    rw [Nat.cast_add, Nat.cast_one] at hb
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    exact (prob_mono le_rfl (by linarith) (by linarith) (fun _ h => h.2)).trans hb
  · have hf (x : Sample m (m+1)) :
        ¬(metricGood c₂ c₃ (mat (masked Z x)) ∧ kills q v (mat (masked Z x))) :=
      fun h => hex ⟨_, h⟩
    simp only [prob, hf, ite_false, sum_const_zero]
    split <;> positivity

end FiniteMath.Boundary
end
