module

public import FiniteMath.ExactWalk.ExchangeBase
public import FiniteMath.ExactWalk.WalshParseval

@[expose] public section

/-!
# Characters of two independent bit sums

After Fourier expansion of the bounded weight, a character separates
the two input blocks and then each coordinate within a block. Parseval
and Cauchy–Schwarz leave one sum of products of squared bit factors.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {F R H : Type} [Fintype F] [Fintype R] [AddCommGroup H]

/-- Every bit independently contributes the constant term and one phased term. -/
lemma walsh_phase (a : R → H) (z : R → ℂ) (χ : AddChar H ℂ) :
    ∑ x : R → Bit, phase z x * χ (bitSum a x) = ∏ i, (1 + z i * χ (a i)) := by
  simp only [phase, bitSum, char_sum, AddChar.map_nsmul_eq_pow, ← prod_mul_distrib, ← mul_pow]
  rw [← Fintype.prod_sum (κ := fun _ : R => Bit) (fun i b => (z i * χ (a i)) ^ b.val)]
  simp_rw [sum_bits]
  simp [show (1 : Bit).val = 1 by decide]

/-- Writing the answer in terms of normalized bit factors brings out the
square of the number of bit patterns. This also covers the empty block. -/
lemma walsh_phase_sq (a : R → H) (z : R → ℂ) (χ : AddChar H ℂ) :
    ‖∑ x : R → Bit, phase z x * χ (bitSum a x)‖ ^ 2 =
      (Fintype.card (R → Bit) : ℝ) ^ 2 * ∏ i, factor (z i) (χ (a i)) ^ 2 := by
  have hfactor (i : R) : ‖1 + z i * χ (a i)‖ = 2 * factor (z i) (χ (a i)) := by
    rw [factor, norm_div, Complex.norm_ofNat]
    ring
  rw [walsh_phase, norm_prod]
  simp_rw [hfactor]
  rw [prod_mul_distrib, prod_const, card_univ, mul_pow, prod_pow, Fintype.card_fun]
  simp [Bit, ZMod.card]

variable [Fintype H]

private lemma walsh_expand (a : F → H) (d : R → H) (z : F → ℂ) (w : R → ℂ)
    (g : H → ℂ) :
    (∑ y : F → Bit, ∑ x : R → Bit, phase z y * (phase w x * g (bitSum a y + bitSum d x))) =
      ∑ χ : AddChar H ℂ, walshCoeff g χ *
        ((∑ y : F → Bit, phase z y * χ (bitSum a y)) *
          (∑ x : R → Bit, phase w x * χ (bitSum d x))) := by
  simp_rw [sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← walsh_inversion g (bitSum a y + bitSum d x)]
  simp_rw [AddChar.map_add_eq_mul, mul_sum]
  exact sum_congr rfl fun χ _ => by ring

/-- The two bit sums may have overlapping images and arbitrary complex phases. -/
theorem walsh_pair_bound (a : F → H) (d : R → H) (z : F → ℂ) (w : R → ℂ)
    (g : H → ℂ) (hg : ∀ t, ‖g t‖ ≤ 1) :
    ‖∑ y : F → Bit, ∑ x : R → Bit, phase z y * (phase w x * g (bitSum a y + bitSum d x))‖ ^ 2 ≤
      ((Fintype.card (F → Bit) : ℝ) * (Fintype.card (R → Bit) : ℝ)) ^ 2 *
        ∑ χ : AddChar H ℂ, (∏ i, factor (z i) (χ (a i)) ^ 2) *
          ∏ j, factor (w j) (χ (d j)) ^ 2 := by
  rw [walsh_expand]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun χ => ‖walshCoeff g χ‖) (fun χ =>
    ‖∑ y : F → Bit, phase z y * χ (bitSum a y)‖ *
      ‖∑ x : R → Bit, phase w x * χ (bitSum d x)‖)).trans ?_
  refine (mul_le_mul_of_nonneg_right (walsh_energy g hg)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
  rw [one_mul, mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [mul_pow, walsh_phase_sq, walsh_phase_sq, mul_pow]
  ring

/-- The coordinate columns reproduce the original bit pattern. -/
lemma walsh_single (y : F → Bit) :
    bitSum (fun i => (Pi.single i 1 : F → Bit)) y = y := by
  funext i
  rw [bitSum, Fintype.sum_apply, Fintype.sum_eq_single i]
  · simp [nsmul_eq_mul]
  · intro j hj
    simp [Ne.symm hj]

/-- Coefficient bound for a parity block represented on the second basis.
Only the weight g must be bounded in modulus by one. -/
theorem walsh_bound (d : R → F → Bit) (z : F → ℂ) (w : R → ℂ)
    (g : (F → Bit) → ℂ) (hg : ∀ t, ‖g t‖ ≤ 1) :
    ‖∑ y : F → Bit, ∑ x : R → Bit, phase z y * (phase w x * g (y + bitSum d x))‖ ^ 2 ≤
      ((Fintype.card (F → Bit) : ℝ) * (Fintype.card (R → Bit) : ℝ)) ^ 2 *
        ∑ χ : AddChar (F → Bit) ℂ, (∏ i, factor (z i) (χ (Pi.single i 1)) ^ 2) *
          ∏ j, factor (w j) (χ (d j)) ^ 2 := by
  simpa only [walsh_single] using
    walsh_pair_bound (fun i => (Pi.single i 1 : F → Bit)) d z w g hg

end LazyWalk.Exact
