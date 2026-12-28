module

public import Review.ExpansionProof.TwoSideInduction
public import Review.ExpansionProof.TwoSideUnion

@[expose] public section

/-!
# Transferring a pair-free square bound to two positive deficits

The square event concerns a sample of size t+1. The remaining tests insert
one factor β per extra row and column, with β arbitrarily close to one half.
The transfer works at an arbitrary square base, including a base above one
half for use independently of the strict square estimate.
-/

noncomputable section
namespace FiniteMath.Boundary

open Filter

namespace TwoSide

variable {a b : ℕ} {T γ β B w : ℝ}

private theorem square_bias {t : ℕ} {δ : ℝ} (ht : 1 ≤ t) (hδ : (t : ℝ)*δ^2 ≤ T) :
    ((t+1 : ℕ) : ℝ)*δ^2 ≤ 2*T := by
  have hg : ((t+1 : ℕ) : ℝ) ≤ 2*t := by exact_mod_cast (show t+1 ≤ 2*t by omega)
  exact (mul_le_mul_of_nonneg_right hg (sq_nonneg δ)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by norm_num))

/-- At each sufficiently large t only a bound on the square of size t+1,
with this very law, is needed. -/
theorem transfer (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (hγ : 0 < γ) (hβ : 1/2 < β) (hβ' : β < 1)
    (hB : γ * β^((a-1)+(b-1)) < B) :
    ∃ s : ℕ, ∃ c w : ℝ, 2 ≤ s ∧ 0 < c ∧ c < B ∧ 0 < w ∧ w ≤ 1 ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (t : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ)
        (fun Y : Sample (t+1) (t+1) => ¬ full (mat Y) ∧ pairFree Y) ≤ γ^(t+1) →
      prob ρ (pos ρ δ) (neg ρ δ) (unbordered (m := t+a) (l := t+b) t s) ≤ c^t := by
  have hβ₀ : 0 < β := by linarith
  have hz : 0 < γ * β^((a-1)+(b-1)) := by positivity
  obtain ⟨c, hc, hc'⟩ := exists_between hB
  obtain ⟨s, w, hs, hw, hw', hbad⟩ :=
    eventually_bad_le (by positivity : 0 ≤ 2*T) hβ hβ' hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbad
  refine ⟨s, c, w, hs, hz.trans hc, hc', hw, hw', ?_⟩
  filter_upwards [eventually_union hz hc ha hb, eventually_ge_atTop 1,
    eventually_ge_atTop N, Square.eventually_bias_small T] with t hu ht htN hd ρ δ hρ hρ' hδ hsq
  have hsmall := hd δ hδ
  exact (unbordered_rates ha hb hs hρ (hρ'.trans hw') hsmall hβ₀.le
    (hN (t+1) (by omega) ρ δ hρ hρ' hsmall (square_bias ht hδ)) hsq).trans hu

/-- Uniform version. A square estimate with doubled bias budget suffices
because t+1 ≤ 2t for positive t. -/
theorem transfer_uniform (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (hγ : 0 < γ) (hβ : 1/2 < β) (hβ' : β < 1)
    (hB : γ * β^((a-1)+(b-1)) < B) (hw : 0 < w)
    (hsq : ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ)*δ^2 ≤ 2*T →
      prob ρ (pos ρ δ) (neg ρ δ)
        (fun Y : Sample n n => ¬ full (mat Y) ∧ pairFree Y) ≤ γ^n) :
    ∃ s : ℕ, ∃ c ρ₀ : ℝ, 2 ≤ s ∧ 0 < c ∧ c < B ∧ 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (unbordered (m := t+a) (l := t+b) t s) ≤ c^t := by
  obtain ⟨s, c, w', hs, hc, hc', hw', _, ht⟩ := transfer ha hb hT hγ hβ hβ' hB
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsq
  refine ⟨s, c, min w' w, hs, hc, hc', lt_min hw' hw, ?_⟩
  filter_upwards [ht, eventually_ge_atTop N, eventually_ge_atTop 1]
    with t h hN' ht' ρ δ hρ hρ' hδ
  obtain ⟨hr, hr'⟩ := le_min_iff.mp hρ'
  exact h ρ δ hρ hr hδ (hN (t+1) (by omega) ρ δ hρ hr' (square_bias ht' hδ))

end TwoSide

/-- The strict unbordered estimate of Lemma 8. The cutoff and all rates
are uniform over the dimension and law, including a = 1 or b = 1. -/
theorem two_side_gap (h : SquareGap) : TwoSideGap := by
  intro a b ha hb T hT
  obtain ⟨w, γ, hw, hγ, hγ', hsq⟩ := h (2*T) (by positivity)
  obtain ⟨β, hβ, hβ', hgap⟩ := TwoSide.exists_strip_base hγ' ((a-1)+(b-1))
  rw [show (a-1)+(b-1)+1 = a+b-1 by omega] at hgap
  exact TwoSide.transfer_uniform ha hb hT hγ hβ hβ' hgap hw hsq

end FiniteMath.Boundary
end
