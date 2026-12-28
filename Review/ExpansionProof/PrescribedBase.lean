module

public import Review.ExpansionProof.Prescribed

@[expose] public section

/-! # Uniform upper exponential base over prescribed real borders -/

noncomputable section
namespace FiniteMath.Boundary

open Filter
open scoped Classical Matrix Topology

namespace Prescribed

variable {p q m l t a b s K : ℕ} {ρ δ : ℝ}

/-- The combined condition used in the proof is exactly independence of
the prescribed rows and exclusion of short nonzero projected relations. -/
theorem longLeft_iff {ι : Type} {A : Matrix (Fin p ⊕ Fin m) ι ℝ} :
    longLeft s A ↔ LinearIndependent ℝ (A.row ∘ Sum.inl) ∧
      ∀ u, u ᵥ* A = 0 → u ∘ Sum.inr ≠ 0 → s < twoSupport (u ∘ Sum.inr) := by
  constructor
  · intro h
    exact ⟨h.independent, fun u hu hn => h u hu (fun he => hn (by rw [he]; rfl))⟩
  rintro ⟨hi, hp⟩ u hu hn
  apply hp u hu
  intro h
  have hr (i : Fin m) : u (.inr i) = 0 := congrFun h i
  rw [Matrix.vecMul_eq_sum, Fintype.sum_sum_type] at hu
  simp only [hr, zero_smul, Finset.sum_const_zero, add_zero] at hu
  have hl := Fintype.linearIndependent_iff.mp hi (u ∘ Sum.inl) hu
  apply hn
  funext i
  cases i with
  | inl i => exact hl i
  | inr i => exact hr i

/-- All border sizes up to K are allowed, together with all choices of
real entries, for a single t and law. -/
def masses (a b K t s : ℕ) (ρ δ : ℝ) : Set ℝ :=
  {v | ∃ p q m l : ℕ, p ≤ K ∧ q ≤ K ∧ p + m = t + a ∧ q + l = t + b ∧
    ∃ (C : Block p q) (F : Block p l) (G : Block m q),
      v = prob ρ (pos ρ δ) (neg ρ δ) (event t s C F G)}

def worstMass (a b K t s : ℕ) (ρ δ : ℝ) : ℝ := sSup (masses a b K t s ρ δ)

theorem event_le_worstMass (hp : p ≤ K) (hq : q ≤ K)
    (hm : p+m = t+a) (hl : q+l = t+b)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (C : Block p q) (F : Block p l) (G : Block m q) :
    prob ρ (pos ρ δ) (neg ρ δ) (event t s C F G) ≤ worstMass a b K t s ρ δ := by
  refine le_csSup ?_ ⟨p, q, m, l, hp, hq, hm, hl, C, F, G, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact prob_le_one hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) (pos_neg_sum _ _) _

theorem worstMass_nonneg (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) :
    0 ≤ worstMass a b K t s ρ δ := by
  apply Real.sSup_nonneg
  rintro _ ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact prob_nonneg hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) _

end Prescribed

/-- The supremum over all borders of bounded sizes is taken before the
limsup in t. The same cutoff works for every fixed size cap and law sequence. -/
theorem prescribed_expBase (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) (hT : 0 ≤ T) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ K : ℕ, ∀ ρ δ : ℕ → ℝ,
    (∀ᶠ t in atTop, 0 ≤ ρ t) → Tendsto ρ atTop (𝓝 0) →
    (∀ᶠ t : ℕ in atTop, (t : ℝ)*(δ t)^2 ≤ T) →
    limsup (fun t : ℕ => (Prescribed.worstMass a b K t s (ρ t) (δ t)) ^ (t : ℝ)⁻¹) atTop ≤
      (1/2 : ℝ)^(a+b-1) := by
  obtain ⟨s, hs, h⟩ := prescribed_tail a b ha hb T hT
  refine ⟨s, hs, ?_⟩
  intro K ρ δ hρ hρ' hδ
  have hp : ∀ᶠ t : ℕ in atTop, 0 ≤ Prescribed.worstMass a b K t s (ρ t) (δ t) := by
    filter_upwards [hρ, hρ'.eventually_le_const zero_lt_one, Square.eventually_bias_small T, hδ]
      with t hr hr' hd ht
    exact Prescribed.worstMass_nonneg hr hr' (hd _ ht)
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hc₀ : 0 < c := lt_trans (by positivity) hc
  obtain ⟨w, hw, hw'⟩ := h c hc
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ (hp.mono fun t ht => Real.rpow_nonneg ht _)) ?_
  filter_upwards [hp, hρ, hρ'.eventually_le_const hw, hδ, hw' K, eventually_gt_atTop 0]
    with t ht hr hr' hd hbound ht'
  have hmass : Prescribed.worstMass a b K t s (ρ t) (δ t) ≤ c^t := by
    refine Real.sSup_le ?_ (pow_nonneg hc₀.le _)
    rintro _ ⟨p, q, m, l, hp', hq, hm, hl, C, F, G, rfl⟩
    exact hbound p q m l hp' hq hm hl _ _ hr hr' hd C F G
  exact (Real.rpow_le_rpow ht hmass (by positivity : 0 ≤ (t : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast hc₀.le ht'.ne')

end FiniteMath.Boundary
end
