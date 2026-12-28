module

public import Review.ExpansionProof.SmithDefs
public import Review.ExpansionProof.SmithRates
public import Review.ExpansionProof.Modular
public import Review.ExpansionProof.Metric
public import Review.ExpansionProof.MeanMarkov
public import Review.ExpansionProof.MaskTail
public import Review.ExpansionProof.Coarse
public import Review.ExpansionProof.Large

@[expose] public section

/-! # Tail of the largest invariant of the rectangular column lattice

This is an unconditional estimate on the original sample. The low-order
character sum retains its own parity denominator. We take a union with
three exceptional events only after using the lower count on good samples.
-/

noncomputable section
namespace FiniteMath.Boundary

open Filter
open scoped Classical

namespace Smith

private theorem union_four {m l : ℕ} {r p b : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (E A B C D : Sample m l → Prop)
    (he : ∀ x, E x → ((A x ∨ B x) ∨ C x) ∨ D x) :
    prob r p b E ≤ prob r p b A + prob r p b B + prob r p b C + prob r p b D := by
  refine (prob_mono hr hp hb he).trans ?_
  refine (prob_or_le hr hp hb _ _).trans (add_le_add ?_ le_rfl)
  refine (prob_or_le hr hp hb _ _).trans (add_le_add ?_ le_rfl)
  exact prob_or_le hr hp hb A B

theorem collect {m : ℕ} {ρ δ κ z c₂ c₃ lam : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hd : |δ| ≤ 1/4) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => largeExponent κ (mat x)) ≤
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) =>
      (full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)) ∧
        largeExponent κ (mat x) ∧
        ¬ ∃ p : ℕ, p.Prime ∧ z < (p:ℝ) ∧ deficient p (mat x)) +
    prob ρ (pos ρ δ) (neg ρ δ) (metricBad c₂ c₃ : Sample m (m+1) → Prop) +
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => ¬ MaskGood lam (mask x)) +
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) =>
      ∃ p : ℕ, p.Prime ∧ z < (p:ℝ) ∧ deficient p (mat x)) := by
  have hd' : |δ| ≤ 1 / 2 := hd.trans (by norm_num)
  apply union_four hρ (pos_nonneg hρ' hd') (neg_nonneg hρ' hd')
  intro x h
  by_cases hp : ∃ p : ℕ, p.Prime ∧ z < (p:ℝ) ∧ deficient p (mat x)
  · exact Or.inr hp
  left
  by_cases hmask : MaskGood lam (mask x)
  · left
    by_cases hm : metricGood c₂ c₃ (mat x)
    · exact Or.inl ⟨⟨h.1,hm,hmask⟩,h,hp⟩
    · exact Or.inr ⟨h.1,hm⟩
  · exact Or.inr hmask

end Smith

/-- For each bias budget and positive exponent threshold the exceptional
probability is exponentially small, uniformly throughout a positive window. -/
theorem smith_tail : SmithTail := by
  intro T κ hκ
  obtain ⟨c₀, hc₀, hmod⟩ := modular_bound
  obtain ⟨c₂,c₃,d,h₂,h₃,hd,h₂₃,hmetric⟩ :=
    eventually_metric_bound_strict hc₀ (by norm_num : (0:ℝ) < 1/16)
      (hmod.mono fun m h => h (m+1) (by omega) le_rfl)
  let t := min κ (c₂/4)
  have ht : 0 < t := lt_min hκ (by positivity)
  let lam := min c₃ (t/4)
  have hl : 0 < lam := lt_min h₃ (by positivity)
  have hmean := mean_bound c₂ c₃ lam (t/4) h₂ h₂₃.le hl (min_le_left _ _) (by positivity)
  obtain ⟨r₁, hr₁, hmask⟩ := eventually_prob_bad_mask_le lam hl
  obtain ⟨r₂, f, hr₂, hf, N, hcoarse⟩ := coarse_rank_failure T
  obtain ⟨a, ha, hlarge⟩ := large_primes t c₀ f (1/16) ht hc₀ hf (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hmod
  let r := min (1/4 : ℝ) (min r₁ r₂)
  let c := min (t/2) (min d (min 1 a)) / 2
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 < r := lt_min (by norm_num) (lt_min hr₁ hr₂)
  refine ⟨r, c, hr, hc, ?_⟩
  filter_upwards [hmean, hmask, hmetric, hlarge,
    eventually_ge_atTop (2 * (M + N)), Smith.eventually_five hc, Smith.eventually_five ht,
    Smith.eventually_small T (by norm_num : (0 : ℝ) < 1 / 10),
    Smith.eventually_small T (by positivity : 0 < (t / 4) / 16)] with
      m hm hma hme hla hmN hc5 ht5 hbias hdsmall
  intro ρ δ hρ hρr hδ
  obtain ⟨hρ₄, hρmin⟩ := le_min_iff.mp hρr
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρmin
  have hρ' : ρ ≤ 1 := hρ₄.trans (by norm_num)
  have hδ₁ := hbias δ hδ
  have hδ₄ : |δ| ≤ 1/4 := hδ₁.trans (by norm_num)
  obtain ⟨hp,hb,hp',hb'⟩ := Smith.entry_bounds hρ hρ₄ hδ₁
  have hgood := mean_markov hρ hρ' hδ₄ (hm ρ δ hρ hρ' hδ₄ (hdsmall δ hδ))
    (by linarith only [ht5] : 1 ≤ Real.exp (t*m))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left κ (c₂/4))
      (Nat.cast_nonneg m))) (Smith.cutoff (min_le_right _ _) ht ht5)
  have hprob := Smith.normalized hl (min_le_right _ _) hgood
  have hme' := hme ρ (pos ρ δ) (neg ρ δ) hρ hp hb (hρ₄.trans (by norm_num))
    hp' hb' (pos_neg_sum _ _)
  have hlarge' := hla ρ (pos ρ δ) (neg ρ δ) hρ ((by norm_num : (0:ℝ) ≤ 1/4).trans hp)
    ((by norm_num : (0:ℝ) ≤ 1/4).trans hb) (pos_neg_sum _ _)
    (fun j hj hj' => hcoarse j (by omega) ρ δ hρ hρ₂
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj' : (j:ℝ) ≤ m) (sq_nonneg δ)).trans hδ))
    (fun j hj _ => hM j (by omega) j le_rfl (by omega) ρ (pos ρ δ) (neg ρ δ) hρ hp hb
      (hρ₄.trans (by norm_num)) hp' hb' (pos_neg_sum _ _))
  have hc' : 2*c ≤ min (t/2) (min d (min 1 a)) := by unfold c; linarith only
  obtain ⟨hct,hc''⟩ := le_min_iff.mp hc'
  obtain ⟨hcd,hc'''⟩ := le_min_iff.mp hc''
  obtain ⟨hc1,hca⟩ := le_min_iff.mp hc'''
  refine (Smith.collect (c₂ := c₂) (c₃ := c₃) (lam := lam) (z := Real.exp (t*m))
    hρ hρ' hδ₄).trans ?_
  exact (add_le_add (add_le_add (add_le_add hprob hme') (hma ρ δ hρ hρ₁))
    hlarge').trans (Smith.sum_cost hct hcd hc1 hca hc5)

#print axioms smith_tail

end FiniteMath.Boundary
end
