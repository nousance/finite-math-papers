module

public import Review.NearFair.Analytic.OneSidedFrameAbsorption

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

/-- Third-scale Lemma 8.1, closed for actual rectangular biased-sign matrices.
The frame and net scales are chosen before the fixed row deficit and the bias. -/
theorem exists_one_sided_compressible_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ ≤ 1 ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ J : ℕ,
            ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
              ∀ m : ℕ, m ≤ n → n - m ≤ J →
                ∀ p : ℝ, |p - 1 / 2| ≤ 1 / 200 →
                  prob (bernMat p (Fin m) (Fin n))
                    (fun W => HasCompressibleFrame d δ ν (signMatrixRect W)) ≤
                    (max p (1 - p)) ^ (((d : ℝ) - 1 / 10) * n) := by
  obtain ⟨t, ht, hfinite⟩ := oneFrame_finite d
  obtain ⟨K, hK, hspec⟩ := exists_one_frame_norm_constant d
  obtain ⟨ν₀, hν₀, hnu⟩ := exists_frame_nu d hK ht
  have hν₀1 : ν₀ ≤ 1 := (hnu ν₀ hν₀ le_rfl).1
  refine ⟨ν₀, hν₀, hν₀1, ?_⟩
  intro ν hν hνcap
  obtain ⟨hν1, hsmall, hscale⟩ := hnu ν hν hνcap
  obtain ⟨δ₀, hδ₀, hδ₀half, hdelta⟩ := exists_frame_delta d hν
  refine ⟨δ₀, hδ₀, hδ₀half, ?_⟩
  intro δ hδ hδcap J
  obtain ⟨N, hN1, hdecay⟩ := one_frame_uniform_decay d J hd
  refine ⟨N + 2 * J, by omega, ?_⟩
  intro n hn m hmn hdef p hp
  have hshape : n ≤ 2 * m := by omega
  have habs := abs_le.mp hp
  have hp0 : (1 : ℝ) / 4 ≤ p := by linarith
  have hp1 : p ≤ (3 : ℝ) / 4 := by linarith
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
  have hh1 : max p (1 - p) ≤ 101 / 200 := max_le (by linarith) (by linarith)
  have hfin := hfinite m n k p K δ ν θ hp0 hp1 (by linarith) hν hν1 hsmall hθ hθ1
    hshape hkn le_rfl hscale
  have hnet := one_frame_entropy_le hh (frameThetaRoot_pos d) (frameThetaRoot_le_one d)
    hr hr1 hG d m n k J hmn hdef hkr (one_frame_entropy_budget d hG)
  have he : G ^ k = (3 / ν) ^ (d * k) := by dsimp [G]; rw [← pow_mul]
  rw [he] at hnet
  change (n.choose k : ℝ) * (3 / ν) ^ (d * k) * (4 * (n : ℝ) + 3) ^ d *
      frameTensorBase θ ((max p (1 - p)) ^ d) ^ m ≤ _ at hnet
  have hspecM : (729 * Real.exp (-K ^ 2 / 64)) ^ m ≤ ((1 : ℝ) / 2) ^ (2 * d * n) := by
    calc _ ≤ (((1 : ℝ) / 2) ^ (4 * d)) ^ m := pow_le_pow_left₀ (by positivity) hspec m
      _ = ((1 : ℝ) / 2) ^ (4 * d * m) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith only [hshape])
  exact (hfin.trans (add_le_add hspecM hnet)).trans
    (hdecay n (by omega) (max p (1 - p)) hh hh1)

end

end FiniteMath.NearFair.Analytic
