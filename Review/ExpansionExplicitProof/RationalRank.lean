module

public import Review.ExpansionExplicitProof.RationalSlice

@[expose] public section

/-! # Rational rank failure of a square costs at most exp(-c₀m/2) -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Matrix Filter FiniteMath.Review.ExpansionIndex
open scoped Classical Real

variable {m l q : ℕ} {r p b : ℝ}

private def L₁ : ℕ := ⌈2 * π ^ 2 * ((96 : ℝ) ^ 2 * 16)⌉₊

/-- Singular, with a likely annihilator and none of bounded support. -/
private def heavy (r p b : ℝ) (q : ℕ) (x : Sample m l) : Prop :=
  (∃ v, primitive q v ∧ kills q v (mat x) ∧ Real.exp (-(c₀*m)) < atom r p b q v) ∧
    ¬ Sparse.boundedEvent L₁ 3 x

private def heavyLevel (r p b : ℝ) (q d k : ℕ) (F : Finset (Fin m)) (x : Sample m l) : Prop :=
  d = 1 ∧ ∃ v, rationalWitness r p b β (Real.exp (-(c₀*m)) * (3/2 : ℝ)^k) q F x v

private theorem heavy_cover (hr : 0 ≤ r) (hp : 1/4 ≤ p) (hb : 1/4 ≤ b) (hsum : r + p + b = 1)
    (hq : q.Prime) (hL : L₁.factorial < q) (hq' : 16 / (q : ℝ) < Real.exp (-(c₀*m)))
    (x : Sample m l) (hx : heavy r p b q x) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) < 16 / Real.exp (-(c₀*m)) ∧
      ∃ k ∈ range (⌊(c₀ * m) / Real.log (3 / 2)⌋₊ + 1),
      ∃ F : Finset (Fin m), (F.card : ℝ) * (-Real.log (1 - β / 4)) ≤ c₀ * m ∧
        heavyLevel r p b q d k F x := by
  obtain ⟨⟨v, hv, hkill, hbig⟩, hns⟩ := hx
  have : NeZero q := ⟨hq.ne_zero⟩
  have hβ : 0 < β := by unfold β; norm_num
  have hβ' : β ≤ 1/2 := by unfold β; norm_num
  have hμ := Sparse.iid_law (α := Fin m) _
    (Sparse.symbol_law hr (by linarith : 0 ≤ p) (by linarith : 0 ≤ b) hsum)
  obtain ⟨hs, hg⟩ := density_bounds
  have hsparse : ∀ d : ℕ, d ∣ q → 2 < d → ∀ w : Fin m → ℤ,
      (∃ c : Fin m → ℤ, (d : ℤ) ∣ (∑ i, w i * c i) - 1) →
      (∀ j, (d : ℤ) ∣ ∑ i, w i * mat x i j) →
      L₁ < (univ.filter fun i => ¬ (d : ℤ) ∣ w i).card := by
    intro d hd h2 w hw hk
    obtain rfl | rfl := (Nat.dvd_prime hq).mp hd
    · omega
    · exact lt_of_not_ge fun h => hns (short_to_three hL x w hw hk h)
  obtain ⟨F, hF, hfit⟩ := Auxiliary.choose_positions (q := q) (mat x) v hv hkill hsparse
    hr hp hb hsum hβ hβ' hs hg (hq'.trans hbig) hbig.le
  have hle : atom r p b q v ≤ 1 := by
    refine le_trans (sum_le_sum fun y _ => ?_) hμ.2.le
    split
    · exact le_rfl
    · exact hμ.1 y
  obtain ⟨k, hk, hlo, hhi⟩ := Minimal.exists_geometric_level (Real.exp_pos _) hbig hle
  refine ⟨1, one_pos, ?_, k, ?_, F, hF, rfl, v, hkill, hhi.le, ?_⟩
  · rw [lt_div_iff₀ (Real.exp_pos _), Nat.cast_one, one_mul]
    have : Real.exp (-(c₀*m)) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold c₀; simp)
    linarith
  · simpa only [Minimal.levelIndices, one_div, ← Real.exp_neg, neg_neg, Real.log_exp] using hk
  · have h₀ : 0 ≤ Minimal.level (Real.exp (-(c₀*m))) k := by
      unfold Minimal.level
      positivity
    exact le_trans (pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h₀)
      (mul_le_mul_of_nonneg_left hlo (by norm_num)) _) hfit

private theorem heavy_bound :
    ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, q.Prime → L₁.factorial < q →
      16 / (q : ℝ) < Real.exp (-(c₀*m)) →
      ∀ r p b : ℝ, 0 ≤ r → 1/4 ≤ p → 1/4 ≤ b → r + p + b = 1 →
        prob (m := m) (l := m) r p b (heavy r p b q) ≤ Real.exp (-(1/16 : ℝ)*m) := by
  have hβ : 0 < β := by unfold β; norm_num
  have hβ' : β ≤ 1/2 := by unfold β; norm_num
  have hc : 0 < c₀ := by unfold c₀; norm_num
  filter_upwards [Entropy.eventually_trial_cost_le β c₀ hβ hβ' hc
    (by unfold c₀; norm_num) free_proportion, eventually_ge_atTop 1] with m htrial hm
  intro q hq hL hq' r p b hr hp hb hsum
  have hp₀ : 0 ≤ p := by linarith
  have hb₀ : 0 ≤ b := by linarith
  refine le_trans ?_ (htrial m le_rfl (Nat.le_succ m))
  refine Layers.layers_bound (-Real.log (1 - β / 4)) c₀ m m hc le_rfl (Nat.le_succ m)
    (weight r p b) (heavy r p b q) (heavyLevel r p b q)
    (weight_nonneg hr hp₀ hb₀) (heavy_cover hr hp hb hsum hq hL hq') ?_
  intro d _ _ k _ F _ u _
  have hu : 0 ≤ u := by unfold u; positivity
  have h₂ : (1 : ℝ) ≤ ((2 * m ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 2*m^2)
  by_cases hd : d = 1
  · have h := rational_slice (u := u) m F le_rfl hr hp₀ hb₀ hsum hβ.le (by linarith : β ≤ 1) hu hq
    simp only [heavyLevel, hd, true_and]
    refine (h.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_right (by positivity) h₂
  · simp only [heavyLevel, hd, false_and, ite_false, sum_const_zero, zero_mul]
    positivity

private theorem short_bound :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 0 ≤ p → 0 ≤ b → r ≤ 3/5 → p ≤ 3/5 → b ≤ 3/5 → r + p + b = 1 →
      prob (m := m) (l := m) r p b (Sparse.boundedEvent L₁ 3) ≤ Real.exp (-(1/8 : ℝ)*m) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (8 * (Real.log (3 : ℕ) + (L₁ : ℝ) * Real.log (4 * ((3 : ℕ) : ℝ))))
  filter_upwards [h, eventually_ge_atTop L₁] with m hm hL r p b hr hp hb hr' hp' hb' hsum
  exact Sparse.bounded_order_exp m m L₁ 3 le_rfl hL (by norm_num)
    ((le_div_iff₀' (by norm_num)).mpr hm)
    hr hp hb hr' hp' hb' hsum

/-- The estimate for rational rank failure of a square under the entry bounds of Lemma 4. -/
theorem rational_rank :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 1/4 ≤ p → 1/4 ≤ b → r ≤ 3/5 → p ≤ 3/5 → b ≤ 3/5 → r + p + b = 1 →
      prob (m := m) (l := m) r p b (fun x => ¬ full (mat x)) ≤ Real.exp (-(c₀*m/2)) := by
  have hc : 0 < c₀ := by unfold c₀; norm_num
  have hgrow : ∀ᶠ m : ℕ in atTop, (m : ℝ) + 2 ≤ Real.exp (c₀ * m / 2) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16 / c₀ ^ 2 + 2)
    filter_upwards [h] with m hm
    have h₁ := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c₀ * (m : ℝ) / 2)
    refine le_trans ?_ h₁
    have h₂ : 16 ≤ c₀ ^ 2 * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm (sq_nonneg c₀)
      rw [mul_add, mul_div_cancel₀ _ (by positivity : c₀ ^ 2 ≠ 0)] at this
      nlinarith [sq_nonneg c₀]
    have h₃ : (2 : ℝ) ≤ m := le_trans (by linarith [show 0 ≤ 16 / c₀ ^ 2 by positivity]) hm
    nlinarith [mul_le_mul_of_nonneg_right h₂ (by positivity : (0 : ℝ) ≤ m), mul_pos hc hc]
  filter_upwards [heavy_bound, short_bound, hgrow, eventually_ge_atTop 1] with m hA hB hC hm
  intro r p b hr hp hb hr' hp' hb' hsum
  have hp₀ : 0 ≤ p := by linarith
  have hb₀ : 0 ≤ b := by linarith
  let ε := Real.exp (-(c₀*m))
  have hε : 0 < ε := Real.exp_pos _
  obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (max (L₁.factorial + 1) (⌊16 / ε⌋₊ + 1))
  have hL : L₁.factorial < q := (le_max_left _ _).trans hqbig
  have hq' : 16 / (q : ℝ) < ε := by
    have h₁ : 16 / ε < q := (Nat.lt_floor_add_one _).trans_le (by
      exact_mod_cast (le_max_right _ _).trans hqbig)
    have h₂ : (0 : ℝ) < q := by exact_mod_cast hq.pos
    rw [div_lt_iff₀ hε] at h₁
    rw [div_lt_iff₀ h₂]
    linarith
  have hsmall : prob (m := m) (l := m) r p b (smallNormals r p b q ε) ≤ m * ε := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact smallNormals_le hr hp₀ hb₀ hsum hε.le hq n
  have hcover : ∀ x : Sample m m, ¬ full (mat x) →
      smallNormals r p b q ε x ∨ (heavy r p b q x ∨ Sparse.boundedEvent L₁ 3 x) := by
    intro x hx
    by_cases h₁ : smallNormals r p b q ε x
    · exact .inl h₁
    · by_cases h₂ : Sparse.boundedEvent L₁ 3 x
      · exact .inr (.inr h₂)
      · refine .inr (.inl ⟨?_, h₂⟩)
        by_contra! h₃
        exact h₁ ⟨singular_mod hx hq, h₃⟩
  have h₁ : Real.exp (-(1/16 : ℝ)*m) ≤ ε := Real.exp_le_exp.mpr (by
    unfold c₀
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have h₂ : Real.exp (-(1/8 : ℝ)*m) ≤ ε := Real.exp_le_exp.mpr (by
    unfold c₀
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  calc
    _ ≤ (m : ℝ) * ε + (ε + ε) :=
      (prob_mono hr hp₀ hb₀ hcover).trans ((prob_or_le hr hp₀ hb₀ _ _).trans
        (add_le_add hsmall ((prob_or_le hr hp₀ hb₀ _ _).trans
          (add_le_add ((hA q hq hL hq' r p b hr hp hb hsum).trans h₁)
            ((hB r p b hr hp₀ hb₀ hr' hp' hb' hsum).trans h₂)))))
    _ = ((m : ℝ) + 2) * ε := by ring
    _ ≤ Real.exp (c₀ * m / 2) * ε := mul_le_mul_of_nonneg_right hC hε.le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

end FiniteMath.Boundary.Explicit
end
