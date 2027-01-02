module

public import Review.NearFair.Analytic.BalancedPairBounds
public import Review.NearFair.Analytic.CircuitPairProbability
public import Review.NearFair.Analytic.ThetaCover

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem forcesSignedPair_disallowed {ι : Type*} {m n : ℕ}
    (e : ι ↪ Fin m) (μ : ι → Bool) (P : (ι → Bool) → Prop)
    (hP : ForcesSignedPair P) (W : Fin m → Fin n → Bool)
    (hp : NoProportionalRows (signMatrixRect W))
    (hcols : ∀ j, P (fun i => xor (μ i) (W (e i) j))) : False := by
  obtain ⟨i, j, hij, s, hs⟩ := hP
  apply hp (e i) (e j) (e.injective.ne hij) (copySign (xor (μ i) (xor s (μ j))))
  funext l
  exact sign_eq_of_flipped_pair (μ i) (μ j) s (W (e i) l) (W (e j) l)
    (hs _ (hcols l))

theorem forcesTheta_disallowed {ι : Type*} {m n : ℕ}
    (e : ι ↪ Fin m) (μ : ι → Bool) (P : (ι → Bool) → Prop)
    (hP : ForcesTheta P) (W : Fin m → Fin n → Bool)
    (hp : NoThetaRows W)
    (hcols : ∀ j, P (fun i => xor (μ i) (W (e i) j))) : False := by
  obtain ⟨f, σ, hs⟩ := hP
  apply noThetaRows_forbids_embedded W hp (f.trans e) (fun i => xor (σ i) (μ (f i)))
  intro j
  simpa only [Bool.xor_assoc, Function.Embedding.trans_apply] using hs _ (hcols j)

theorem prob_embedded_pattern_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n D : ℕ} {p h q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (hq : 0 ≤ q) (hd : Fintype.card ι ≤ D)
    (e : ι ↪ Fin m) (μ : ι → Bool) (P : (ι → Bool) → Prop)
    (hcard : (((univ : Finset (ι → Bool)).filter P).card : ℝ) ≤
      q * 2 ^ Fintype.card ι) :
    prob (bernMat p (Fin m) (Fin n))
      (columnEvent (fun v => P (fun i => xor (μ i) (v (e i))))) ≤
      (q * (2 * h) ^ D) ^ n := by
  have hh : 0 ≤ h := hp0.trans hph
  have h2h : 1 ≤ 2 * h := by linarith
  have hcol := columnMass_flip_le_of_card hp0 hp1 hph hqh μ P hcard
  have he := columnMass_embedding p e (fun x => P (fun i => xor (μ i) (x i)))
  change columnMass p (fun v => P (fun i => xor (μ i) (v (e i)))) = _ at he
  rw [prob_columnEvent, Fintype.card_fin, he]
  apply pow_le_pow_left₀ ((isLaw_bernVec hp0 hp1 ι).prob_nonneg _) _ n
  apply hcol.trans
  calc q * 2 ^ Fintype.card ι * h ^ Fintype.card ι =
      q * (2 * h) ^ Fintype.card ι := by rw [mul_pow]; ring
    _ ≤ q * (2 * h) ^ D := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2h hd) hq

theorem prob_le_of_event_false {m n : ℕ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (E : (Fin m → Fin n → Bool) → Prop) (hE : ∀ W, E W → False) :
    prob (bernMat p (Fin m) (Fin n)) E ≤ q := by
  have h := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg hE
  have hz : prob (bernMat p (Fin m) (Fin n)) (fun _ => False) = 0 := by simp [prob, ind]
  exact (hz ▸ h).trans hq

/-- Distinct-support four-circuits outside the canonical theta family. -/
theorem four_four_noTheta_probability {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (a b : Fin 4 ↪ Fin m) (σ τ : Fin 4 → Bool)
    (hab : selectedSet a ≠ selectedSet b) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W) ≤
      ((9 / 64 : ℝ) * (2 * h) ^ 8) ^ n := by
  obtain ⟨N, t, e, μ, h1, h2, hz, hnorm⟩ := balancedCircuits_pair_normal_form a b σ τ
  have hzpos : 0 < N 1 := by
    rw [hz]
    exact sdiff_card_pos_of_same_card_ne _ _ (by simp [selectedSet]) hab
  have hd : Fintype.card (PairFiber N t) ≤ 8 := by rw [pairFiber_card]; omega
  have hh : 0 ≤ h := hp0.trans hph
  rcases fiber_44_classify N t h1 h2 hzpos with hc | hf | ht
  · have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
      (fun W (hW : BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W) => hnorm W hW.1 hW.2.1)
    apply hm.trans (prob_embedded_pattern_le hp0 hp1 hph hqh (by norm_num) hd
      e μ (fiberPairPattern N t) ?_)
    convert hc using 1
    congr 1
    congr 1
    ext x
    simp only [mem_filter]
  · apply prob_le_of_event_false hp0 hp1 (by positivity)
    intro W hW
    exact forcesSignedPair_disallowed e μ _ hf W hW.2.2.1 (hnorm W hW.1 hW.2.1)
  · apply prob_le_of_event_false hp0 hp1 (by positivity)
    intro W hW
    exact forcesTheta_disallowed e μ _ ht W hW.2.2.2 (hnorm W hW.1 hW.2.1)

/-- A four-circuit and a six-circuit under pairlessness. -/
theorem four_six_pairless_probability {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (a : Fin 4 ↪ Fin m) (b : Fin 6 ↪ Fin m) (σ : Fin 4 → Bool) (τ : Fin 6 → Bool) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W)) ≤
      ((9 / 64 : ℝ) * (2 * h) ^ 10) ^ n := by
  obtain ⟨N, t, e, μ, h1, h2, hz, hnorm⟩ := balancedCircuits_pair_normal_form a b σ τ
  have hd : Fintype.card (PairFiber N t) ≤ 10 := by rw [pairFiber_card]; omega
  have hh : 0 ≤ h := hp0.trans hph
  rcases fiber_46_classify N t h1 h2 with hc | hf
  · have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
      (fun W (hW : BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W)) => hnorm W hW.1 hW.2.1)
    apply hm.trans (prob_embedded_pattern_le hp0 hp1 hph hqh (by norm_num) hd
      e μ (fiberPairPattern N t) ?_)
    convert hc using 1
    congr 1
    congr 1
    ext x
    simp only [mem_filter]
  · apply prob_le_of_event_false hp0 hp1 (by positivity)
    intro W hW
    exact forcesSignedPair_disallowed e μ _ hf W hW.2.2 (hnorm W hW.1 hW.2.1)

/-- Distinct-support six-circuits under pairlessness. The stronger no-four
restriction needed in the square assembly is unnecessary for this bound. -/
theorem six_six_pairless_probability {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (a b : Fin 6 ↪ Fin m) (σ τ : Fin 6 → Bool)
    (hab : selectedSet a ≠ selectedSet b) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W)) ≤
      ((1 / 8 : ℝ) * (2 * h) ^ 12) ^ n := by
  obtain ⟨N, t, e, μ, h1, h2, hz, hnorm⟩ := balancedCircuits_pair_normal_form a b σ τ
  have hzpos : 0 < N 1 := by
    rw [hz]
    exact sdiff_card_pos_of_same_card_ne _ _ (by simp [selectedSet]) hab
  have hd : Fintype.card (PairFiber N t) ≤ 12 := by rw [pairFiber_card]; omega
  have hh : 0 ≤ h := hp0.trans hph
  rcases fiber_66_classify N t h1 h2 hzpos with hc | hf
  · have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
      (fun W (hW : BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W)) => hnorm W hW.1 hW.2.1)
    apply hm.trans (prob_embedded_pattern_le hp0 hp1 hph hqh (by norm_num) hd
      e μ (fiberPairPattern N t) ?_)
    convert hc using 1
    congr 1
    congr 1
    ext x
    simp only [mem_filter]
  · apply prob_le_of_event_false hp0 hp1 (by positivity)
    intro W hW
    exact forcesSignedPair_disallowed e μ _ hf W hW.2.2 (hnorm W hW.1 hW.2.1)

end

end FiniteMath.NearFair.Analytic
