module

public import Review.NearFair.Analytic.FrameCover
public import Review.NearFair.Compressible.Spectral

@[expose] public section

/-! # An explicit finite bound for two compressible kernel frames -/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

theorem centeredNorm_failure_le_exp {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) (n : ℕ) :
    prob (bernMat p (Fin n) (Fin n)) (fun A => ¬Compressible.CenteredNormEvent p K A) ≤
      (81 * Real.exp (-(K ^ 2 / 64))) ^ n := by
  have hs := Rectangular.prob_spectralBad_le (K := K / 2) hp0 hp1
    (by positivity : (0 : ℝ) ≤ K / 2) n n
  have hm : prob (bernMat p (Fin n) (Fin n)) (fun A => ¬Compressible.CenteredNormEvent p K A) ≤
      prob (bernMat p (Fin n) (Fin n))
        (fun A => ¬∀ x : Fin n → ℝ,
          l2norm ((shiftMat (-p) A).mulVec x) ≤ (K / 2) * Real.sqrt n * l2norm x) := by
    apply prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    intro A hA hbit
    apply hA
    intro x
    rw [Compressible.centeredAction_eq_shift, Tikhomirov.Compressible.l2norm_smul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_left (hbit x) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h]
  have he : (K / 2) ^ 2 / 16 = K ^ 2 / 64 := by ring
  have htail := Rectangular.spectral_term_le (K := K / 2) (n := n) (m := n) le_rfl
  rw [he] at htail
  exact (hm.trans hs).trans htail

theorem frameRadius_scale {d n k : ℕ} {K ν τ θ : ℝ}
    (hK : 0 ≤ K) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hθ : 0 ≤ θ)
    (hk : 2 * k ≤ n)
    (hscale : (d : ℝ) * (22 * K * ν) ^ 2 ≤ 25 * τ ^ 2 * θ) :
    Real.sqrt d * frameRadius K ν n ≤ τ * Real.sqrt (θ * (n - k : ℕ)) := by
  have hnk : k ≤ n := by omega
  have hdim : (n : ℝ) ≤ 2 * (n - k : ℕ) := by exact_mod_cast (show n ≤ 2 * (n - k) by omega)
  have hmul := mul_le_mul_of_nonneg_right hscale (by positivity : (0 : ℝ) ≤ (n : ℝ) / 50)
  have hrow := mul_le_mul_of_nonneg_left hdim (mul_nonneg (sq_nonneg τ) hθ)
  apply (sq_le_sq₀ (by unfold frameRadius; positivity) (by positivity)).mp
  simp only [frameRadius, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    Real.sq_sqrt (show (0 : ℝ) ≤ (1 / 50 : ℝ) * n by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ θ * (n - k : ℕ) by positivity)]
  nlinarith only [hmul, hrow]

/-- The two-frame estimate with all finite entropy and norm costs displayed.
The radius is chosen before the matrix dimension, bias, sparsity and net scale. -/
theorem bothFrames_finite (d : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, ∀ p K δ ν θ : ℝ,
      1 / 4 ≤ p → p ≤ 3 / 4 → 1 ≤ K →
      0 < ν → ν ≤ 1 → (d : ℝ) * ν ≤ 1 / 4 →
      0 < θ → θ ≤ 1 → 2 * k ≤ n → ⌊(d : ℝ) * δ * n⌋₊ ≤ k →
      (d : ℝ) * (22 * K * ν) ^ 2 ≤ 25 * τ ^ 2 * θ →
      prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames d δ ν) ≤
        2 * (81 * Real.exp (-(K ^ 2 / 64))) ^ n +
          (n.choose k : ℝ) ^ 2 * (3 / ν) ^ (2 * d * k) *
            (4 * (n : ℝ) + 3) ^ (2 * d) *
              frameTensorBase θ ((max p (1 - p)) ^ d) ^ (2 * (n - k)) := by
  obtain ⟨τ, hτ, hradius⟩ := exists_frame_radius d
  refine ⟨τ, hτ, ?_⟩
  intro n k p K δ ν θ hpquarter hpthreequarter hK hν hν1 hsmall hθ hθ1 hk hfloor hscale
  have hp0 : 0 ≤ p := by linarith only [hpquarter]
  have hp1 : p ≤ 1 := by linarith only [hpthreequarter]
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hkn : k ≤ n := by omega
  obtain ⟨N, hN⟩ := exists_frame_nets (d := d) (n := n) hν hν1 hsmall
  let b := frameTensorBase θ ((max p (1 - p)) ^ d)
  let B := (3 / ν) ^ (d * k) * (4 * (n : ℝ) + 3) ^ d * b ^ (n - k)
  have hb : 0 ≤ b := frameTensorBase_nonneg hθ (pow_nonneg (hp0.trans (le_max_left _ _)) d)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ frameRadius K ν n := by unfold frameRadius; positivity
  have hsc := frameRadius_scale hK0 hν.le hτ.le hθ.le hk hscale
  have hblock (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) :
      prob (bernMat p (Fin n) (Fin n)) (FrameBlock I (N J) ν (frameRadius K ν n)) ≤ B := by
    have hc : Iᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hI]
    have hscI : Real.sqrt d * frameRadius K ν n ≤ τ * Real.sqrt (θ * Iᶜ.card) := by
      rw [hc]
      exact hsc
    have hpnt : ∀ V ∈ N J, ∀ a ∈ frameGrid d n,
        prob (bernMat p (Fin n) (Fin n))
          (FrameApproxOn Iᶜ (frameRadius K ν n) V (frameShift ν a)) ≤ b ^ (n - k) := by
      intro V hV a _
      have hVs := (hN J).sound V hV
      have h := hradius n Iᶜ V hVs.1 hVs.2.2 p hpquarter hpthreequarter
        (frameShift ν a) θ (frameRadius K ν n) hθ hθ1 hR hscI
      simpa only [hc] using h
    have hcN := (hN J).card_le
    rw [hJ] at hcN
    exact (frameBlock_prob_le hp0 hp1 I (N J) hpnt).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcN (by positivity)) (pow_nonneg hb _))
  have hfin := bothFrames_prob_le_of_blocks hp0 hp1 hK hν hsmall hkn hfloor N hN hB hblock
  have hspec := centeredNorm_failure_le_exp hp0 hp1 hK0 n
  have halg : (n.choose k : ℝ) ^ 2 * B ^ 2 =
      (n.choose k : ℝ) ^ 2 * (3 / ν) ^ (2 * d * k) *
        (4 * (n : ℝ) + 3) ^ (2 * d) * b ^ (2 * (n - k)) := by
    dsimp only [B]
    simp only [mul_pow, ← pow_mul]
    ring_nf
  rw [halg] at hfin
  exact hfin.trans (add_le_add
    (mul_le_mul_of_nonneg_left hspec (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)

end

end FiniteMath.NearFair.Analytic
