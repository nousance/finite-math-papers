module

public import FiniteMath.FiniteLaw.JSSSparseReduction
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# The exponential corank rate from the translated dense estimate

A polynomial number of choices costs no exponential rate. The sparse
and dense parts can have the same per-dimension base, including zero.
-/

noncomputable section
open Filter Finset Matrix Topology
open scoped Classical
namespace JSS
namespace Sparse

lemma cost_rate_le {β α₀ : ℝ} (hβ : 0 ≤ β) (hb : β ≤ α₀) (k n : ℕ) :
    cost β k n (fun r n => (α₀ ^ r) ^ n) ≤ ((k : ℝ) + 1) * (α₀ ^ k) ^ n := by
  have ha := hβ.trans hb
  have hle (d : ℕ) (hd : d ∈ range k) :
      (β ^ d) ^ n * (α₀ ^ (k-d)) ^ n ≤ (α₀ ^ k) ^ n := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg hβ d) (pow_le_pow_left₀ hβ hb d) n)
      (pow_nonneg (pow_nonneg ha (k-d)) n)) ?_
    rw [← mul_pow, ← pow_add, Nat.add_sub_of_le (mem_range.mp hd).le]
  unfold cost
  refine le_trans (add_le_add
    (pow_le_pow_left₀ (pow_nonneg hβ k) (pow_le_pow_left₀ hβ hb k) n)
    (sum_le_card_nsmul _ _ _ hle)) ?_
  rw [card_range, nsmul_eq_mul, add_mul, one_mul, add_comm]

lemma polynomial_absorption {x y C : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hC : 0 ≤ C) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 1)^e * x^n ≤ y^n := by
  have hy := hx.trans_lt hxy
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one e
    (div_nonneg hx hy.le) ((div_lt_one hy).mpr hxy)).const_mul (C * 2 ^ e)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hn h1
  have hm : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    rw [two_mul]
    exact add_le_add_right (Nat.one_le_cast.mpr h1) _
  change C * 2 ^ e * ((n : ℝ) ^ e * (x / y) ^ n) < 1 at hn
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (pow_pos hy n)] at hn
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hm e) hC) (pow_nonneg hx n)) ?_
  rw [mul_pow, ← mul_assoc]
  exact le_trans (le_of_eq (mul_assoc _ _ _)) hn.le

end Sparse

/-- Numerical bound on the full right-hand side in the finite reduction. -/
theorem sparse_rate_bound (q W : ℕ) {k : ℕ} {β α₀ α : ℝ}
    (hk : 0 < k) (hβ : 0 ≤ β) (hb : β ≤ α₀) (hα : α₀ < α) :
    ∀ᶠ n : ℕ in atTop,
      (sparseFactor q W k : ℝ) * ((n : ℝ) + 1) ^ (4 * pivotBound W k) *
      ((β ^ k) ^ n + ∑ d ∈ range k, (β ^ d) ^ n * (α₀ ^ (k - d)) ^ n) ≤ (α ^ k) ^ n := by
  have ht := Sparse.polynomial_absorption (pow_nonneg (hβ.trans hb) k)
    (pow_lt_pow_left₀ hα (hβ.trans hb) hk.ne')
    (C := (sparseFactor q W k : ℝ) * ((k : ℝ)+1)) (by positivity) (4 * pivotBound W k)
  filter_upwards [ht] with n hn
  refine le_trans (mul_le_mul_of_nonneg_left (Sparse.cost_rate_le hβ hb k n)
    (by positivity)) ?_
  exact le_trans (le_of_eq (by ring)) hn

/-- The tall estimate is required only on the constant-width strip that
can arise from a pivot. The dense and sparse bases may agree. -/
theorem sparse_rate {q W k : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] {a : ι → ℤ_[q]} {w : ι → ℝ} {β α₀ α : ℝ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if PadicInt.toZMod (a i) = 0 then w i else 0) ≤ β)
    (hb : β ≤ α₀) (hα : α₀ < α)
    (hdense : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → r ≤ k →
      ∀ m h : ℕ, h ≤ m → m ≤ 2*h →
        m ≤ n → n ≤ h + pivotBound W k →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then
              ∏ i, ∏ j, w (X i j) else 0) ≤ (α₀ ^ r) ^ n) :
    ∀ᶠ n : ℕ in atTop, (∑ X : Matrix (Fin n) (Fin n) ι,
      if ((X.map a).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n then
        ∏ i, ∏ j, w (X i j) else 0) ≤ (α ^ k) ^ n := by
  let F (r n : ℕ) := (α₀ ^ r) ^ n
  filter_upwards [hdense, eventually_ge_atTop (2 * pivotBound W k),
    sparse_rate_bound q W hk hβ hb hα] with n htall hn hrate
  have hF (r : ℕ) : 0 ≤ F r n := pow_nonneg (pow_nonneg (hβ.trans hb) r) n
  exact le_trans (sparse_reduction hpos hsum ha hk hβ hm hz F hF
    (denseInput_of_tall hn F htall)) hrate

end JSS
