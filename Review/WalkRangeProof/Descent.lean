module

public import Review.WalkRangeProof.Flow

@[expose] public section

/-!
# Comparing the two ends of a path

Differentiating the integral of the product in the path parameter gives the weighted
mean of the flow terms. The mean flow bound therefore makes a^k times the square of the
integral decrease from the lower end of the path to one.
-/

noncomputable section
namespace LazyWalk.Range

open MeasureTheory Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {c : ι → Fin n → ℤ} {P : Matrix ι ι ℝ}
  {U : ι → Fin n → ℝ} {k : ℕ}

private lemma continuous_fac_joint {be : ℝ → ℝ} (hb : ContinuousOn be (Set.Ioi 0)) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi 0) (e : Fin n → ℤ) :
    ContinuousOn (fun z : ℝ × T n => fac z.1 (be z.1) (tt e z.2)) (s ×ˢ Set.univ) := by
  have h₁ : ContinuousOn (fun z : ℝ × T n => be z.1) (s ×ˢ Set.univ) :=
    (hb.mono hs).comp continuousOn_fst fun z hz => hz.1
  have h₂ : ContinuousOn (fun z : ℝ × T n => tt e z.2) (s ×ˢ Set.univ) :=
    ((continuous_tt e).comp continuous_snd).continuousOn
  exact (continuousOn_const.sub ((continuousOn_fst.mul h₂).div_const 2)).sub (h₁.mul (h₂.pow 2))

theorem integral_deriv {be be' : ι → ℝ → ℝ}
    (hd : ∀ i, ∀ a : ℝ, 0 < a → HasDerivAt (be i) (be' i a) a)
    (hc : ∀ i, ContinuousOn (be' i) (Set.Ioi 0)) {a : ℝ} (ha : 0 < a)
    (hF : ∀ i t, 0 ≤ t → t ≤ 1 → 0 < fac a (be i a) t) :
    HasDerivAt (fun a => ∫ θ : T n, ∏ i, fac a (be i a) (tt (c i) θ))
      (-(∫ θ : T n, (∏ i, fac a (be i a) (tt (c i) θ)) *
        ∑ i, (a * tt (c i) θ + 2 * a * be' i a * tt (c i) θ ^ 2) / fac a (be i a) (tt (c i) θ)) /
        (2 * a)) a := by
  have hb (i) : ContinuousOn (be i) (Set.Ioi 0) :=
    fun x hx => (hd i x hx).continuousAt.continuousWithinAt
  have hsub : Set.Icc (a / 2) (a + 1) ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le (by linarith) hx.1
  have h := paramDeriv (n := n) (W := fun a θ => ∏ i, fac a (be i a) (tt (c i) θ))
    (W' := fun a θ => ∑ i, (∏ j ∈ univ.erase i, fac a (be j a) (tt (c j) θ)) *
      (-(tt (c i) θ / 2) - be' i a * tt (c i) θ ^ 2)) (a₀ := a) (s := Set.Icc (a / 2) (a + 1))
    isCompact_Icc (Icc_mem_nhds (by linarith) (by linarith))
    (fun a => continuous_finsetProd _ fun i _ => by unfold fac; fun_prop) ?_ ?_
  · refine h.congr_deriv ?_
    rw [← integral_neg, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    rw [neg_div, mul_div_assoc, sum_div, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hn := (hF i (tt (c i) θ) (tt_nonneg _ _) (tt_le_one _ _)).ne'
    rw [← mul_prod_erase univ (fun j => fac a (be j a) (tt (c j) θ)) (mem_univ i)]
    field_simp
    ring
  · refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul
      (continuousOn_finsetProd _ fun j _ => continuous_fac_joint (hb j) hsub (c j)) ?_
    have h₁ : ContinuousOn (fun z : ℝ × T n => be' i z.1)
        (Set.Icc (a / 2) (a + 1) ×ˢ Set.univ) :=
      ((hc i).mono hsub).comp continuousOn_fst fun z hz => hz.1
    have h₂ : ContinuousOn (fun z : ℝ × T n => tt (c i) z.2)
        (Set.Icc (a / 2) (a + 1) ×ˢ Set.univ) :=
      ((continuous_tt (c i)).comp continuous_snd).continuousOn
    exact (h₂.div_const 2).neg.sub (h₁.mul (h₂.pow 2))
  · intro θ x hx
    have hx0 : 0 < x := hsub hx
    have hp := HasDerivAt.fun_finsetProd (u := univ)
      (f := fun i a => fac a (be i a) (tt (c i) θ))
      (f' := fun i => -(tt (c i) θ / 2) - be' i x * tt (c i) θ ^ 2) (x := x) (fun i _ => ?_)
    · refine hp.congr_deriv ?_
      exact sum_congr rfl fun i _ => by rw [smul_eq_mul]
    · have h₁ := ((((hasDerivAt_id x).mul_const (tt (c i) θ)).div_const 2).const_sub 1).sub
        ((hd i x hx0).mul_const (tt (c i) θ ^ 2))
      refine h₁.congr_deriv ?_
      ring

theorem path_compare (hP : RowSpace c P U k) {a₀ : ℝ} (h₀ : 0 < a₀) (h₁ : a₀ ≤ 1)
    {be be' κ : ι → ℝ → ℝ}
    (hd : ∀ i, ∀ a : ℝ, 0 < a → HasDerivAt (be i) (be' i a) a)
    (hc : ∀ i, ContinuousOn (be' i) (Set.Ioi 0))
    (hF : ∀ i a, a₀ ≤ a → a ≤ 1 → ∀ t, 0 ≤ t → t ≤ 1 → 0 < fac a (be i a) t)
    (hs : ∀ i a, a₀ ≤ a → a ≤ 1 → Slack a (P i i) (be i a) (be' i a) (κ i a)) :
    (∫ θ : T n, ∏ i, fac 1 (be i 1) (tt (c i) θ)) ^ 2 ≤
      a₀ ^ k * (∫ θ : T n, ∏ i, fac a₀ (be i a₀) (tt (c i) θ)) ^ 2 := by
  let E := fun a => ∫ θ : T n, ∏ i, fac a (be i a) (tt (c i) θ)
  let N := fun a => ∫ θ : T n, (∏ i, fac a (be i a) (tt (c i) θ)) *
        ∑ i, (a * tt (c i) θ + 2 * a * be' i a * tt (c i) θ ^ 2) / fac a (be i a) (tt (c i) θ)
  have hE (a : ℝ) (ha : a ∈ Set.Icc a₀ 1) : HasDerivAt E (-(N a) / (2 * a)) a :=
    integral_deriv hd hc (h₀.trans_le ha.1) fun i => hF i a ha.1 ha.2
  have hE0 (a : ℝ) (ha : a ∈ Set.Icc a₀ 1) : 0 ≤ E a :=
    integral_nonneg fun θ => prod_nonneg fun i _ =>
      (hF i a ha.1 ha.2 _ (tt_nonneg _ _) (tt_le_one _ _)).le
  have hN (a : ℝ) (ha : a ∈ Set.Icc a₀ 1) : (k : ℝ) * E a ≤ N a :=
    mean_flow hP (h₀.trans_le ha.1) _ _ _ (fun i => hF i a ha.1 ha.2) fun i => hs i a ha.1 ha.2
  let g := fun a => a ^ k * E a ^ 2
  have hg (a : ℝ) (ha : a ∈ Set.Icc a₀ 1) :
      HasDerivAt g ((k : ℝ) * a ^ (k - 1) * E a ^ 2 +
        a ^ k * (2 * E a * (-(N a) / (2 * a)))) a := by
    refine ((hasDerivAt_pow k a).mul ((hE a ha).pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hanti : AntitoneOn g (Set.Icc a₀ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a₀ 1)
      (fun a ha => (hg a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hg a (interior_subset ha)).differentiableAt.differentiableWithinAt) ?_
    intro a ha
    have ha' := interior_subset ha
    have hp : 0 < a := h₀.trans_le ha'.1
    rw [(hg a ha').deriv]
    have hk : (k : ℝ) * a ^ (k - 1) = k * a ^ k / a := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [eq_div_iff hp.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hk]
    have he : (k : ℝ) * a ^ k / a * E a ^ 2 + a ^ k * (2 * E a * (-(N a) / (2 * a))) =
        a ^ k / a * (E a * (k * E a - N a)) := by
      field_simp
      ring
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (hE0 a ha') (by linarith [hN a ha']))
  have h := hanti (Set.left_mem_Icc.mpr h₁) (Set.right_mem_Icc.mpr h₁) h₁
  simpa only [g, one_pow, one_mul] using h

end LazyWalk.Range
