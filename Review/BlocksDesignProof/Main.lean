module

public import Review.BlocksDesignProof.Risk
public import Review.BlocksDesignProof.Input

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The order of the risk -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

def rate (h n N : ℕ) : ℝ :=
  if h = 1 then ((n:ℝ) * N)^(-(1/2:ℝ))
  else (N:ℝ)^(-(1/2:ℝ)) + (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((4*h-2 : ℕ):ℝ)))

def rateDrawn (ρ : ℝ) (h n N : ℕ) : ℝ := if h = 1 then rate h n N + ρ^N else rate h n N

theorem rate_eq {h : ℕ} (hh : 1 ≤ h) (n N : ℕ) : LostRisk.rate 1 h n N = rate h n N := by
  unfold rate
  split_ifs with h1
  · subst h1; rw [rate_one, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · exact rate_many h1 hh n N

theorem rateDrawn_eq {h : ℕ} (hh : 1 ≤ h) (ρ : ℝ) (n N : ℕ) : drawnRate ρ h n N = rateDrawn ρ h n N := by
  unfold rateDrawn drawnRate
  split_ifs with h1
  · subst h1; rw [← rate_eq le_rfl, rate_one]
  · rw [← rate_eq hh, rate_many h1 hh]

variable {ι : Type*} [Fintype ι]

def risk (R : Kind ι) (b h n N : ℕ) : ℝ≥0∞ :=
  ⨅ (T : Data ι b n N → Measure (ι → ℝ)) (_ : estimator R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), error T μ

def riskDrawn (R : Kind ι) {b : ℕ} (w : Blk ι b → ℝ) (h n N : ℕ) : ℝ≥0∞ :=
  ⨅ (T : Drawn ι b n N → Measure (ι → ℝ)) (_ : drawnEstimator R T),
    ⨆ (μ : Measure (ι → ℝ)) (_ : isLaw μ ∧ atMost h μ), drawnError w T μ

theorem one_balanced (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) : ∃ C : ℕ → ℝ,
    ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      ∃ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T ∧
        ∀ h, 1 ≤ h → 2*h < bound m b → 2*h-1 ≤ n → ∀ μ, isLaw μ → atMost h μ →
          error T μ ≤ ENNReal.ofReal (C h * rate h n N) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm' : b < Fintype.card (Fin m) := by simpa using hm
  obtain ⟨C, _, hC⟩ := balanced_upper (ι := Fin m) hb hm'.le fun B => labelled hm' B
  refine ⟨C, fun R hR n N hn hN => ?_⟩
  obtain ⟨T, eT, hT⟩ := hC R hR n N hn hN
  refine ⟨T, eT, fun h h1 h2 h3 μ lμ aμ => ?_⟩
  rw [← rate_eq h1]
  exact hT h h1 (by rwa [Fintype.card_fin]) h3 μ lμ aμ

theorem one_drawn (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ C : ℕ → ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      ∃ T : Drawn (Fin m) b n N → Measure (Fin m → ℝ), drawnEstimator R T ∧
        ∀ h, 1 ≤ h → 2*h < bound m b → 2*h-1 ≤ n → ∀ μ, isLaw μ → atMost h μ →
          drawnError w T μ ≤ ENNReal.ofReal (C h * rateDrawn (together w) h n N) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm' : b < Fintype.card (Fin m) := by simpa using hm
  obtain ⟨C, hC⟩ := random_upper (ι := Fin m) hb hm' (fun B => labelled hm' B) w hw
  refine ⟨C, fun R hR n N hn hN => ?_⟩
  obtain ⟨T, eT, hT⟩ := hC R hR n N hn hN
  refine ⟨T, eT, fun h h1 h2 h3 μ lμ aμ => ?_⟩
  rw [← rateDrawn_eq h1]
  exact hT h h1 (by rwa [Fintype.card_fin]) h3 μ lμ aμ

theorem order_balanced (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n N : ℕ, 2*h-1 ≤ n → 1 ≤ N →
        ENNReal.ofReal (a * rate h n N) ≤ risk R b h n N ∧
          risk R b h n N ≤ ENNReal.ofReal (C * rate h n N) := by
  obtain ⟨a, a0, ha⟩ := balanced_lower m b hb hm h h0
  obtain ⟨C, hC⟩ := one_balanced m b hb hm
  refine ⟨a, C h, a0, fun R hR n N hn hN => ⟨le_iInf₂ fun T hT => ?_, ?_⟩⟩
  · obtain ⟨μ, lμ, aμ, l⟩ := ha R hR n N hn hN T hT
    rw [rate_eq h0] at l
    exact l.trans (le_iSup₂_of_le μ ⟨lμ, aμ⟩ le_rfl)
  · obtain ⟨T, eT, hT⟩ := hC R hR n N (by omega) hN
    exact iInf₂_le_of_le T eT (iSup₂_le fun μ hμ => hT h h0 hh hn μ hμ.1 hμ.2)

theorem order_drawn (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h) (hh : 2*h < bound m b)
    (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n N : ℕ, 2*h-1 ≤ n → 1 ≤ N →
        ENNReal.ofReal (a * rateDrawn (together w) h n N) ≤ riskDrawn R w h n N ∧
          riskDrawn R w h n N ≤ ENNReal.ofReal (C * rateDrawn (together w) h n N) := by
  obtain ⟨a, a0, ha⟩ := random_lower m b hb hm w hw h h0
  obtain ⟨C, hC⟩ := one_drawn m b hb hm w hw
  refine ⟨a, C h, a0, fun R hR n N hn hN => ⟨le_iInf₂ fun T hT => ?_, ?_⟩⟩
  · obtain ⟨μ, lμ, aμ, l⟩ := ha R hR n N hn hN T hT
    rw [rateDrawn_eq h0] at l
    exact l.trans (le_iSup₂_of_le μ ⟨lμ, aμ⟩ le_rfl)
  · obtain ⟨T, eT, hT⟩ := hC R hR n N (by omega) hN
    exact iInf₂_le_of_le T eT (iSup₂_le fun μ hμ => hT h h0 hh hn μ hμ.1 hμ.2)

end Design
end ChangingBlocks
