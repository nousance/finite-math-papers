module

public import Review.NearFair.Analytic.ThetaCircuitCertificate
public import Review.NearFair.Analytic.ThetaCircuitNormalForm

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

/-- Third-scale Lemma 1.8 under the actual biased matrix law. A circuit
independent of the theta's two real relation vectors has the stated mass. -/
theorem theta_circuit_pairless_probability {m n r : ℕ} (hr : r = 4 ∨ r = 6)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hph : p ≤ h) (hqh : 1 - p ≤ h)
    (l : ThetaLabel m) (b : Fin r ↪ Fin m) (τ : Fin r → Bool)
    (hind : embeddedRelation b (fun i => copySign (τ i)) ∉ thetaSpace l) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => columnEvent (thetaLabelPattern l) W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W)) ≤
      ((9 / 128 : ℝ) * (2 * h) ^ 12) ^ n := by
  obtain ⟨t, a, e, μ, hcount, hspan, hnorm⟩ := thetaCircuit_canonical_form l b τ
  have ht : t ≤ 6 := by rcases hr with hr | hr <;> omega
  have hd : Fintype.card (ThetaCircuitFiber t) ≤ 12 := by
    simp only [ThetaCircuitFiber, Fintype.card_sum, Fintype.card_fin]
    omega
  have hclass : 128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep a) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep a) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep a)) := by
    rcases hr with rfl | rfl
    · exact thetaCircuit_rep_4_classify a t hcount
    · exact thetaCircuit_rep_6_classify a t hcount
  have hh : 0 ≤ h := hp0.trans hph
  rcases hclass with hc | hf | hs
  · have hcR : (128 : ℝ) * (((univ : Finset (ThetaCircuitFiber t → Bool)).filter
        (thetaCircuitPattern (thetaCircuitRep a) t)).card : ℝ) ≤ 9 * (2 : ℝ) ^ (6 + t) := by
      exact_mod_cast hc
    have hmass : (((univ : Finset (ThetaCircuitFiber t → Bool)).filter
        (thetaCircuitPattern (thetaCircuitRep a) t)).card : ℝ) ≤
          (9 / 128 : ℝ) * 2 ^ Fintype.card (ThetaCircuitFiber t) := by
      simp only [ThetaCircuitFiber, Fintype.card_sum, Fintype.card_fin]
      linarith
    have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
      (fun W (hW : columnEvent (thetaLabelPattern l) W ∧ BalancedCircuitOn b τ W ∧
        NoProportionalRows (signMatrixRect W)) => hnorm W hW.1 hW.2.1)
    apply hm.trans (prob_embedded_pattern_le hp0 hp1 hph hqh (by norm_num) hd
      e μ (thetaCircuitPattern (thetaCircuitRep a) t) ?_)
    convert hmass using 1
    congr 1
    congr 1
    ext x
    simp only [mem_filter]
  · apply prob_le_of_event_false hp0 hp1 (by positivity)
    intro W hW
    exact forcesSignedPair_disallowed e μ _ hf W hW.2.2 (hnorm W hW.1 hW.2.1)
  · exact False.elim (hind (hspan hs))

#print axioms theta_circuit_pairless_probability

end

end FiniteMath.NearFair.Analytic
