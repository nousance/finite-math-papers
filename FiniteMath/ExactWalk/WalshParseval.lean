module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Normalized finite Fourier coefficients

The coefficient uses normalized counting measure on the group.
Inversion and Parseval therefore use plain sums over its characters.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical ComplexConjugate

variable {H : Type} [AddCommGroup H] [Fintype H]

/-- Fourier coefficient at χ, averaged over the group with the negative phase. -/
def walshCoeff (g : H → ℂ) (χ : AddChar H ℂ) : ℂ :=
  (∑ x, χ (-x) * g x) / (Fintype.card H : ℂ)

theorem walsh_inversion (g : H → ℂ) (t : H) :
    ∑ χ : AddChar H ℂ, walshCoeff g χ * χ t = g t := by
  have term (χ : AddChar H ℂ) (x : H) :
      χ (-x) * g x * χ t = χ (t - x) * g x := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  have hn : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [walshCoeff, div_mul_eq_mul_div, sum_mul, term]
  rw [← sum_div, sum_comm]
  simp_rw [← sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [ite_mul, hn]

private lemma walsh_conj (g : H → ℂ) (χ : AddChar H ℂ) :
    conj (walshCoeff g χ) = (∑ x, χ x * conj (g x)) / (Fintype.card H : ℂ) := by
  simp only [walshCoeff, map_div₀, map_sum, map_mul, map_natCast,
    ← AddChar.map_neg_eq_conj, neg_neg]

/-- Parseval with the average on the input side. -/
theorem walsh_parseval (g : H → ℂ) :
    ∑ χ : AddChar H ℂ, ‖walshCoeff g χ‖ ^ 2 =
      (∑ t, ‖g t‖ ^ 2) / (Fintype.card H : ℝ) := by
  have cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.sq_norm, Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [cast, walsh_conj, ← mul_div_assoc, mul_sum, ← mul_assoc]
  rw [← sum_div, sum_comm]
  simp_rw [← sum_mul, walsh_inversion]

/-- An input bounded pointwise by one has at most unit Fourier energy. -/
theorem walsh_energy (g : H → ℂ) (hg : ∀ t, ‖g t‖ ≤ 1) :
    ∑ χ : AddChar H ℂ, ‖walshCoeff g χ‖ ^ 2 ≤ 1 := by
  have hn : 0 < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [walsh_parseval, div_le_iff₀ hn, one_mul]
  calc
    _ ≤ ∑ _ : H, (1 : ℝ) := sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hg i)
    _ = _ := by simp

end LazyWalk.Exact
