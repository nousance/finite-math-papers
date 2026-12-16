module

public import FiniteMath.Corank.ScalarInterp
public import FiniteMath.Corank.ScalarPhases
public import Mathlib.Analysis.Fourier.ZMod

@[expose] public section

/-!
# Binary scalar restriction

For 0 < α and 2^α < q, the scalar moment inequality holds simultaneously
for every mass s in [0,1] and every sufficiently large k.  The proof works
for any q distinct unit phases whose sum is zero.  The last theorem gives
the positive real coefficient version for the standard character on Z/q.
-/

noncomputable section
namespace Scalar
open Filter
open scoped ComplexConjugate

private lemma exchange {z : ℂ} (hz : ‖z‖ = 1) (a b : ℂ) :
    ‖a + z*b‖ = ‖conj b + z*conj a‖ := by
  have h : z * conj (a + z*b) = conj b + z*conj a := by
    rw [map_add, map_mul, mul_add, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp [add_comm]
  rw [← h, norm_mul, hz, Complex.norm_conj, one_mul]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem eventually_half (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (hzsum : ∑ i, z i = 0)
    {α : ℝ} (hα : 0 < α) (hq : 2 ^ α < (Fintype.card ι:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 → ∀ a b : ℂ,
      ‖a‖ ≤ (1-s) ^ (1-α/(2*k:ℝ)) → ‖b‖ ≤ s ^ (1-α/(2*k:ℝ)) →
      ∑ i, ‖a + z i * b‖ ^ (2*k) ≤ (Fintype.card ι:ℝ) := by
  obtain ⟨d, hd, hgap⟩ := phase_gap z hz hinj
  have hq' : 1 < (Fintype.card ι:ℝ) := (Real.one_lt_rpow (by norm_num) hα).trans hq
  have hk0 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1
  have hk1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * α)
  filter_upwards [hk0, hk1, eventually_exponent α,
    eventually_envelope hα hq hq' (by positivity : 0 < d/8)] with k hk hk' hr' hen
  intro s hs hs' a b ha hb
  have h1 : 0 ≤ 1-s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hkpos : 0 < (k:ℝ) := by linarith
  have hr : α / k ≤ 1/2 := (div_le_iff₀ hkpos).mpr (by linarith)
  have hr0 : 0 ≤ α / k := by positivity
  rw [show α / (2*k:ℝ) = α / k / 2 by ring] at ha hb
  rcases le_total ((k:ℝ)*s) (1/1024) with hks | hks
  · exact small_mass z hz hzsum hk hr hr' hs hs1 hks ha hb
  have hT : (1-s) ^ (1-α/k/2) + s ^ (1-α/k/2) ≤ 2 := by
    have h : 0 ≤ 1-α/k/2 := by linarith
    linarith only [Real.rpow_le_one h1 (by linarith) h, Real.rpow_le_one hs hs1 h]
  have hAB : s/2 ≤ (1-s) ^ (1-α/k/2) * s ^ (1-α/k/2) := by
    have h : 1-α/k/2 ≤ 1 := by linarith
    have hA : 1/2 ≤ (1-s) ^ (1-α/k/2) :=
      le_trans (by linarith : (1:ℝ)/2 ≤ 1-s) (Real.self_le_rpow_of_le_one h1 (by linarith) h)
    rw [div_eq_inv_mul]
    exact mul_le_mul (by simpa only [one_div] using hA)
      (Real.self_le_rpow_of_le_one hs hs1 h) hs (by positivity)
  refine (separated_moment z hz hd hgap ha hb hT hs hAB k).trans ?_
  have hcard : 0 ≤ (Fintype.card ι:ℝ)-1 := by linarith
  exact (mul_le_mul_of_nonneg_right (aligned_moment hs hs' hkpos hα.le (by linarith))
    (by positivity)).trans (hen s hs hs1 hks)

/-- Scalar restriction for a finite family of distinct, centered unit phases. -/
theorem eventually_phases (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (hzsum : ∑ i, z i = 0)
    {α : ℝ} (hα : 0 < α) (hq : 2 ^ α < (Fintype.card ι:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ a b : ℂ,
      ‖a‖ ≤ (1-s) ^ (1-α/(2*k:ℝ)) → ‖b‖ ≤ s ^ (1-α/(2*k:ℝ)) →
      ∑ i, ‖a + z i * b‖ ^ (2*k) ≤ (Fintype.card ι:ℝ) := by
  filter_upwards [eventually_half z hz hinj hzsum hα hq] with k hk
  intro s hs hs' a b ha hb
  rcases le_total s (1/2) with h | h
  · exact hk s hs h a b ha hb
  simp_rw [fun i => exchange (hz i) a b]
  apply hk (1-s) (by linarith) (by linarith)
  · rwa [Complex.norm_conj, sub_sub_cancel]
  · rwa [Complex.norm_conj]

/-- The standard phases on Z/q, allowing arbitrary complex coefficients. -/
theorem eventually_binary {q : ℕ} [NeZero q] {α : ℝ} (hα : 0 < α)
    (hq : (2:ℝ) ^ α < (q:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ a b : ℂ,
      ‖a‖ ≤ (1-s) ^ (1-α/(2*k:ℝ)) → ‖b‖ ≤ s ^ (1-α/(2*k:ℝ)) →
      ∑ ξ : ZMod q, ‖a + ZMod.stdAddChar ξ * b‖ ^ (2*k) ≤ (q:ℝ) := by
  have hc : 1 < Fintype.card (ZMod q) := by
    rw [ZMod.card]
    exact_mod_cast (Real.one_lt_rpow (by norm_num) hα).trans hq
  have hn : (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 1 := by
    obtain ⟨i,j,hne⟩ := Fintype.one_lt_card_iff.mp hc
    intro heq
    apply hne
    apply ZMod.injective_stdAddChar
    rw [heq, one_apply, one_apply]
  have hz (i : ZMod q) : ‖ZMod.stdAddChar i‖ = 1 := Circle.norm_coe _
  simpa only [ZMod.card] using eventually_phases ZMod.stdAddChar hz
    ZMod.injective_stdAddChar (AddChar.sum_eq_zero_of_ne_one hn) hα (by rwa [ZMod.card])

/-- Inequality (2) of the binary rank-tail argument, with the average
cleared by multiplication by q. -/
theorem eventually_binary_real {q : ℕ} [NeZero q] {α : ℝ} (hα : 0 < α)
    (hq : (2:ℝ) ^ α < (q:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∑ ξ : ZMod q, ‖(((1-s) ^ (1-α/(2*k:ℝ)) : ℝ) : ℂ) +
        ZMod.stdAddChar ξ * ((s ^ (1-α/(2*k:ℝ)) : ℝ) : ℂ)‖ ^ (2*k) ≤ (q:ℝ) := by
  filter_upwards [eventually_binary hα hq] with k hk
  intro s hs hs'
  have h1 : 0 ≤ 1-s := by linarith
  apply hk s hs hs'
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end Scalar
