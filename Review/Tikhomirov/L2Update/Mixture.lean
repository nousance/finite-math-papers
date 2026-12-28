module

public import Review.Tikhomirov.L2Update.Basic

@[expose] public section

/-!
# The `ℓ₂` norm of a convex combination (TeX 1033)

Lemma `l: aux -98745220985-32` of Tikhomirov, "Singularity of random Bernoulli
matrices": if `f, g ∈ ℓ₂(ℤ)` differ by at least `κ` on a finite set `S`, then

`‖p f + (1 - p) g‖₂² ≤ p ‖f‖₂² + (1 - p) ‖g‖₂² - p (1 - p) κ² |S|`.

* `Tikhomirov.L2Update.tsum_mix_sq_eq`: the underlying identity
  `‖p f + (1 - p) g‖₂² = p ‖f‖₂² + (1 - p) ‖g‖₂² - p (1 - p) ‖f - g‖₂²`.
* `Tikhomirov.L2Update.tsum_mix_sq_le`: the lemma.
-/

namespace Tikhomirov.L2Update

theorem summable_sub_sq {f g : ℤ → ℝ} (hf : Summable (fun t => f t ^ 2))
    (hg : Summable (fun t => g t ^ 2)) : Summable (fun t => (f t - g t) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_)
    ((hf.mul_left 2).add (hg.mul_left 2))
  nlinarith [sq_nonneg (f t + g t)]

/-- The parallelogram-type identity behind TeX 1033. -/
theorem tsum_mix_sq_eq {f g : ℤ → ℝ} (hf : Summable (fun t => f t ^ 2))
    (hg : Summable (fun t => g t ^ 2)) (p : ℝ) :
    ∑' t, (p * f t + (1 - p) * g t) ^ 2 =
      p * ∑' t, f t ^ 2 + (1 - p) * ∑' t, g t ^ 2 - p * (1 - p) * ∑' t, (f t - g t) ^ 2 := by
  have hd := summable_sub_sq hf hg
  have hid : ∀ t, (p * f t + (1 - p) * g t) ^ 2 =
      (p * f t ^ 2 + (1 - p) * g t ^ 2) - p * (1 - p) * (f t - g t) ^ 2 := fun t => by ring
  rw [tsum_congr hid,
    Summable.tsum_sub ((hf.mul_left p).add (hg.mul_left (1 - p))) (hd.mul_left _),
    Summable.tsum_add (hf.mul_left p) (hg.mul_left (1 - p)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left]

/-- **TeX 1033.** If `|f - g| ≥ κ` on the finite set `S`, the squared `ℓ₂` norm of
`p f + (1 - p) g` is smaller than the convex combination of the squared norms by at
least `p (1 - p) κ² |S|`. -/
theorem tsum_mix_sq_le {f g : ℤ → ℝ} (hf : Summable (fun t => f t ^ 2))
    (hg : Summable (fun t => g t ^ 2)) {p κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ : 0 < κ)
    (S : Finset ℤ) (hS : ∀ t ∈ S, κ ≤ |f t - g t|) :
    ∑' t, (p * f t + (1 - p) * g t) ^ 2 ≤
      p * ∑' t, f t ^ 2 + (1 - p) * ∑' t, g t ^ 2 - p * (1 - p) * κ ^ 2 * S.card := by
  have hd := summable_sub_sq hf hg
  have hlow : κ ^ 2 * (S.card : ℝ) ≤ ∑' t, (f t - g t) ^ 2 := by
    calc κ ^ 2 * (S.card : ℝ) = ∑ t ∈ S, κ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ S, (f t - g t) ^ 2 := Finset.sum_le_sum (fun t ht => by
          rw [← sq_abs (f t - g t)]
          exact pow_le_pow_left₀ hκ.le (hS t ht) 2)
      _ ≤ ∑' t, (f t - g t) ^ 2 := hd.sum_le_tsum S (fun t _ => sq_nonneg _)
  rw [tsum_mix_sq_eq hf hg p]
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
  have := mul_le_mul_of_nonneg_left hlow hpp
  linarith

end Tikhomirov.L2Update
