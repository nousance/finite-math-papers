module

public import Review.NearFair.Analytic.BothCompressibleFinite
public import Review.NearFair.BothCompressibleAbsorption

@[expose] public section

/-!
# Lemma 9.2: simultaneous compressible kernels, with no analytic hypotheses

The finite block calculation, multivariate small-ball theorem, spectral
bound, nets and parameter choices are all proved in imported modules.
The choices of net scales and matrix-size threshold precede the bias.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem exists_both_compressible_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ ≤ 1 ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
            ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
              ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 3 / 4 →
                prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames d δ ν) ≤
                  (max p (1 - p)) ^ ((2 * d - 1) * n) := by
  obtain ⟨t, ht, hfinite⟩ := bothFrames_finite d
  obtain ⟨K, hK, hspec⟩ := exists_frame_norm_constant d
  obtain ⟨ν₀, hν₀, hnu⟩ := exists_frame_nu d hK ht
  have hν₀1 : ν₀ ≤ 1 := (hnu ν₀ hν₀ le_rfl).1
  refine ⟨ν₀, hν₀, hν₀1, ?_⟩
  intro ν hν hνcap
  obtain ⟨hν1, hsmall, hscale⟩ := hnu ν hν hνcap
  obtain ⟨δ₀, hδ₀, hδ₀half, hdelta⟩ := exists_frame_delta d hν
  refine ⟨δ₀, hδ₀, hδ₀half, ?_⟩
  intro δ hδ hδcap
  obtain ⟨N, hN1, hdecay⟩ := two_frame_uniform_decay d hd
  refine ⟨N, hN1, ?_⟩
  intro n hn p hp0 hp1
  let k : ℕ := ⌊(d : ℝ) * δ * n⌋₊
  let G : ℝ := (3 / ν) ^ d
  let r : ℝ := frameNetRoot d G
  let θ : ℝ := (frameThetaRoot d) ^ 2
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hr : 0 < r := frameNetRoot_pos d hG
  have hr1 : r ≤ 1 := (frameNetRoot_le_hundredth d hG).trans (by norm_num)
  have hθ : 0 < θ := sq_pos_of_pos (frameThetaRoot_pos d)
  have hθ1 : θ ≤ 1 := pow_le_one₀ (frameThetaRoot_pos d).le (frameThetaRoot_le_one d)
  obtain ⟨hkn, hkhalf, hkr⟩ := hdelta δ hδ hδcap n
  have hh : (1 : ℝ) / 2 ≤ max p (1 - p) := by
    by_cases hp : 1 / 2 ≤ p
    · exact hp.trans (le_max_left _ _)
    · exact (show (1 : ℝ) / 2 ≤ 1 - p by linarith).trans (le_max_right _ _)
  have hh1 : max p (1 - p) ≤ 3 / 4 := max_le hp1 (by linarith)
  have hfin := hfinite n k p K δ ν θ hp0 hp1 (by linarith) hν hν1 hsmall hθ hθ1
    hkhalf le_rfl hscale
  have hnet := two_frame_entropy_le hh (frameThetaRoot_pos d) (frameThetaRoot_le_one d)
    hr hr1 hG d n k hkn hkr (frame_entropy_budget d hG)
  have he : G ^ (2 * k) = (3 / ν) ^ (2 * d * k) := by
    dsimp [G]
    rw [← pow_mul]
    congr 1
    ring
  rw [he] at hnet
  change (n.choose k : ℝ) ^ 2 * (3 / ν) ^ (2 * d * k) *
      (4 * (n : ℝ) + 3) ^ (2 * d) *
        frameTensorBase θ ((max p (1 - p)) ^ d) ^ (2 * (n - k)) ≤ _ at hnet
  have hspec' : 81 * Real.exp (-(K ^ 2 / 64)) ≤ ((1 : ℝ) / 2) ^ (2 * d) := by
    rw [show -(K ^ 2 / 64) = -K ^ 2 / 64 by ring]
    exact hspec
  have hspecN := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hspec' n) (by norm_num : (0 : ℝ) ≤ 2)
  exact (hfin.trans (add_le_add hspecN hnet)).trans (hdecay n hn (max p (1 - p)) hh hh1)

end

end NearFair
