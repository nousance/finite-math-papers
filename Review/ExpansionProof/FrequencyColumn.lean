module

public import Review.ExpansionProof.MaskDefs
public import Review.ExpansionProof.FrequencyReduction
public import Review.ExpansionProof.FrequencyTorsion

@[expose] public section

/-! # A masked column of conditionally independent biased signs -/

noncomputable section
namespace FiniteMath.Boundary.Frequency

open Finset
open scoped Classical

open FiniteMath.Review.ExpansionIndex.Upper

variable {m l q : ℕ} {v : Fin m → ℤ} {z : MaskCol m} {A : ZMatrix m l}
  {δ c₂ c₃ lam : ℝ}

/-- The extra factor of two can be needed only at an even modulus, and
only when every odd coordinate is hidden. -/
def hiddenOdd (q : ℕ) (v : Fin m → ℤ) (z : MaskCol m) : Prop :=
  Even q ∧ ∀ i, Odd (v i) → z i = false

private def clip (z : MaskCol m) (v : Fin m → ℤ) : Fin m → ℤ :=
  fun i => if z i then v i else 0

variable [NeZero q]

private def factor (δ : ℝ) (x : ZMod q) : ℂ :=
  ((1/2+δ : ℝ) : ℂ) * ZMod.stdAddChar x + ((1/2-δ : ℝ) : ℂ) * ZMod.stdAddChar (-x)

private theorem factor_bound (hd : |δ| ≤ 1/4) (x : ZMod q) :
    ‖factor δ x‖ ≤ Real.exp (-(‖ZMod.toAddCircle (2 * x)‖ ^ 2) / 2) := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  simpa only [factor, Complex.ofReal_zero, zero_add] using
    ternary_factor_bound x 0 (1/2+δ) (1/2-δ) le_rfl (by linarith) (by linarith) (by ring)

private theorem factor_le_one (hd : |δ| ≤ 1/4) (x : ZMod q) : ‖factor δ x‖ ≤ 1 :=
  (factor_bound hd x).trans (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

private theorem factor_quarter (δ : ℝ) {h : ZMod q} (h2 : 2 * h ≠ 0)
    (h4 : 4 * h = 0) {a : ℤ} (ha : Odd a) :
    ‖factor δ (h * (a : ZMod q))‖ = 2 * |δ| := by
  let t := ZMod.stdAddChar (h * (a : ZMod q))
  have he : factor δ (h * (a : ZMod q)) = ((2 * δ : ℝ) : ℂ) * t := by
    unfold factor t
    rw [quarter_phase h2 h4 ha]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    show ‖t‖ = 1 from Circle.norm_coe _, mul_one]

private def productNorm (δ : ℝ) (v : Fin m → ℤ) (z : MaskCol m) (h : ZMod q) : ℝ :=
  ∏ i, ‖factor δ (h * (clip z v i : ZMod q))‖

private theorem fourier_upper (δ : ℝ) (v : Fin m → ℤ) (z : MaskCol m) :
    (q : ℝ) * maskedAtom δ q v z ≤ ∑ h : ZMod q, productNorm δ v z h := by
  have hs (y : Word m) : ∑ i, v i * vector (maskedCol z y) i =
      ∑ i, clip z v i * letter (y i) := by
    refine sum_congr rfl fun i _ => ?_
    cases hi : z i <;> simp [clip, vector, maskedCol, hi, letter]
  unfold maskedAtom colMass
  simp_rw [hs]
  rw [product_fourier_identity q (clip z v) letter ![0, 1/2+δ, 1/2-δ]]
  refine sum_le_sum fun h _ => (Complex.re_le_norm _).trans_eq ?_
  rw [norm_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp [factor, letter]

private theorem product_le_one (hd : |δ| ≤ 1/4) (h : ZMod q) :
    productNorm δ v z h ≤ 1 :=
  prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => factor_le_one hd _)

private theorem product_quarter (hd : |δ| ≤ 1/4) (h : ZMod q)
    (h2 : 2 * h ≠ 0) (h4 : 4 * h = 0) :
    productNorm δ v z h ≤ if hiddenOdd q v z then 1 else 2 * |δ| := by
  split
  · exact product_le_one hd h
  rename_i hvis
  have hex : ∃ i, Odd (v i) ∧ z i = true := by
    by_contra! hf
    exact hvis ⟨even_of_quarter h2 h4, fun i hi => by simpa using hf i hi⟩
  obtain ⟨i, hi, hz⟩ := hex
  unfold productNorm
  refine (prod_le_prod_of_subset_of_le_one₀ (subset_univ {i})
    (fun _ _ => norm_nonneg _) (fun _ _ _ => factor_le_one hd _)).trans_eq ?_
  rw [prod_singleton, show clip z v i = v i by simp [clip, hz], factor_quarter δ h2 h4 hi]

private theorem clip_energy_lower (hl3 : lam ≤ c₃)
    (hz : ((univ.filter fun i => z i = false).card : ℝ) ≤ lam * m)
    (x : ZMod q) (he : c₃ * m ≤ ∑ i, ‖ZMod.toAddCircle (x * (v i : ZMod q))‖ ^ 2) :
    c₃ * m / 2 ≤ ∑ i, ‖ZMod.toAddCircle (x * (clip z v i : ZMod q))‖ ^ 2 := by
  let D (a : ℤ) := ‖ZMod.toAddCircle (x * (a : ZMod q))‖ ^ 2
  have hD (a : ℤ) : D a ≤ 1/4 := by
    have hb : ‖ZMod.toAddCircle (x * (a : ZMod q))‖ ≤ 1/2 := by
      simpa using AddCircle.norm_le_half_period 1 (x := ZMod.toAddCircle (x * (a : ZMod q)))
        one_ne_zero
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by norm_num)
  have hs : ∑ i, D (v i) ≤
      ∑ i, (D (clip z v i) + if z i = false then (1 : ℝ)/4 else 0) := by
    refine sum_le_sum fun i _ => ?_
    cases hi : z i
    · simpa [hi, clip, D] using hD (v i)
    · simp [hi, clip]
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at hs
  have hmask := hz.trans (mul_le_mul_of_nonneg_right hl3 (Nat.cast_nonneg m))
  change c₃ * m / 2 ≤ ∑ i, D (clip z v i)
  change c₃ * m ≤ ∑ i, D (v i) at he
  linarith only [hs, he, hmask, Nat.cast_nonneg (α := ℝ) (univ.filter fun i => z i = false).card]

private theorem product_decay (hcq : (q : ℝ) ≤ Real.exp (c₂ * m)) (hd : |δ| ≤ 1/4)
    (hl3 : lam ≤ c₃) (hz : ((univ.filter fun i => z i = false).card : ℝ) ≤ lam * m)
    (hp : primitive q v) (hg : metricGood c₂ c₃ A) (hk : kills q v A)
    (h : ZMod q) (h4 : 4 * h ≠ 0) :
    productNorm δ v z h ≤ Real.exp (-(c₃/4*m)) := by
  have hx : 2 * (2 * h) ≠ 0 := by
    rw [← mul_assoc, show (2 : ZMod q) * 2 = 4 by ring]
    exact h4
  have henergy := clip_energy_lower hl3 hz _ (energy_lower hcq hp hg hk (2 * h) hx)
  unfold productNorm
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => factor_bound hd _)).trans ?_
  rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, Real.exp_le_exp]
  simp only [← mul_assoc] at henergy ⊢
  linarith only [henergy]

/-- At odd orders both exceptional order-four frequencies are absent and
there is no row-mask penalty. -/
theorem column_bound_odd (ho : ¬Even q) (hcq : (q : ℝ) ≤ Real.exp (c₂ * m))
    (hd : |δ| ≤ 1/4) (hl3 : lam ≤ c₃)
    (hz : ((univ.filter fun i => z i = false).card : ℝ) ≤ lam * m)
    (hp : primitive q v) (hg : metricGood c₂ c₃ A) (hk : kills q v A) :
    maskedAtom δ q v z ≤ (1 + q * Real.exp (-(c₃/4*m))) / q := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q)), mul_comm]
  refine (fourier_upper δ v z).trans ?_
  have hb := sum_le (D := 0) le_rfl (Real.exp_pos _).le (product_le_one hd)
    (fun _ h2 h4 => (ho (even_of_quarter h2 h4)).elim) (product_decay hcq hd hl3 hz hp hg hk)
  simpa [ho] using hb

private theorem collect_column {T D E : ℝ} (hT : 1 ≤ T) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (p : Prop) :
    T * (1 + if p then 1 else D) + E ≤
      T * Real.exp ((if p then Real.log 2 else 0) + (D + E)) := by
  calc
    _ ≤ T * ((1 + if p then 1 else D) + E) := by
      rw [mul_add T _ E]
      exact add_le_add_right (le_mul_of_one_le_left hE hT) _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hT)
      rw [Real.exp_add]
      split
      · rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        linarith only [Real.add_one_le_exp (D + E), hD, hE]
      · rw [Real.exp_zero, one_mul]
        linarith only [Real.add_one_le_exp (D + E)]

/-- Conditional modular atom for one column. The good matrix `A` is
a witness for the deterministic energy restriction and need not have
the given column or mask. -/
theorem column_bound (hcq : (q : ℝ) ≤ Real.exp (c₂ * m)) (hd : |δ| ≤ 1/4)
    (hl3 : lam ≤ c₃) (hz : ((univ.filter fun i => z i = false).card : ℝ) ≤ lam * m)
    (hp : primitive q v) (hg : metricGood c₂ c₃ A) (hk : kills q v A) :
    maskedAtom δ q v z ≤ ((if Even q then 2 else 1 : ℝ) / q) *
      Real.exp ((if hiddenOdd q v z then Real.log 2 else 0) +
        (2 * |δ| + q * Real.exp (-(c₃/4*m)))) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_comm]
  refine (fourier_upper δ v z).trans ?_
  refine (sum_le ?_ (Real.exp_pos _).le (product_le_one hd) (product_quarter hd)
    (product_decay hcq hd hl3 hz hp hg hk)).trans ?_
  · split <;> positivity
  · exact collect_column (by split <;> norm_num) (by positivity) (by positivity) _

end FiniteMath.Boundary.Frequency
end
