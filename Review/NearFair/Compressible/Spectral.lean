module

public import Review.NearFair.Compressible.KernelNet

@[expose] public section

/-!
# A closed spectral-norm remainder for rectangular sign matrices

The bound is uniform over all biases in `[0,1]`. For a matrix with `n ≤ 2m`,
the centered sign operator has norm at most `64 sqrt m` except with probability
at most `(1/4)^m`. The only probabilistic input is the proved exponential-moment
and quarter-net argument in Tikhomirov's formalization.
-/

namespace NearFair.Compressible

open Finset Tikhomirov TailSmallBall

noncomputable section

theorem centeredAction_eq_shift {m n : ℕ} (p : ℝ) (M : Fin m → Fin n → Bool)
    (x : Fin n → ℝ) :
    centeredAction p M x = (2 : ℝ) • (shiftMat (-p) M).mulVec x := by
  funext i
  simp only [centeredAction, signSum_eq, Pi.smul_apply, smul_eq_mul, shiftMat_mulVec]
  ring

theorem exp_neg_sixtyfour_le : Real.exp (-64) ≤ (1 : ℝ) / 4096 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith
  have h64 : Real.exp 64 = Real.exp 1 ^ 64 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h4096 : (4096 : ℝ) ≤ Real.exp 64 := by
    rw [h64]
    calc (4096 : ℝ) ≤ 2 ^ 64 := by norm_num
      _ ≤ Real.exp 1 ^ 64 := pow_le_pow_left₀ (by norm_num) h2 64
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h4096

theorem centeredNorm_failure_le_quarter {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m n : ℕ) (hshape : n ≤ 2 * m) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => ¬CenteredNormEvent p 64 M) ≤
      (1 / 4 : ℝ) ^ m := by
  have h := Tikhomirov.Compressible.spectral_event hp0 hp1 m n
    (K := 16 * Real.sqrt m) (by positivity)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hnum : (9 : ℝ) ^ n * 9 ^ m * Real.exp (-((16 * Real.sqrt m) ^ 2 / 4)) ≤
      (1 / 4 : ℝ) ^ m := by
    have e1 : (16 * Real.sqrt (m : ℝ)) ^ 2 / 4 = m * 64 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      ring
    have e2 : Real.exp (-((m : ℝ) * 64)) = Real.exp (-64) ^ m := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [e1, e2]
    have hn : (9 : ℝ) ^ n ≤ (9 ^ 2) ^ m := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hshape
    calc (9 : ℝ) ^ n * 9 ^ m * Real.exp (-64) ^ m
        ≤ (9 ^ 2) ^ m * 9 ^ m * (1 / 4096) ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity))
            (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_sixtyfour_le m)
            (by positivity) (by positivity)
      _ = ((729 : ℝ) / 4096) ^ m := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hmono : prob (bernMat p (Fin m) (Fin n)) (fun M =>
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (shiftMat (-p) M) x‖ ≤ 2 * (16 * Real.sqrt m) * ‖x‖) ≤
      prob (bernMat p (Fin m) (Fin n)) (CenteredNormEvent p 64) := by
    refine prob_mono hlaw.nonneg fun M hM x => ?_
    have hx := hM (WithLp.toLp 2 x)
    rw [centeredAction_eq_shift, Tikhomirov.Compressible.l2norm_smul]
    rw [Tikhomirov.Compressible.l2norm_mulVec_eq, Tikhomirov.Compressible.l2norm_eq_norm]
    norm_num
    change 2 * ‖Matrix.toEuclideanLin (shiftMat (-p) M) (WithLp.toLp 2 x)‖ ≤
      64 * Real.sqrt m * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖
    nlinarith
  rw [hlaw.prob_not]
  linarith

theorem centeredNorm_failure_le_quarter_of_ge {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 64 ≤ K) (m n : ℕ) (hshape : n ≤ 2 * m) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => ¬CenteredNormEvent p K M) ≤
      (1 / 4 : ℝ) ^ m := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  refine (prob_mono hlaw.nonneg ?_).trans (centeredNorm_failure_le_quarter hp0 hp1 m n hshape)
  intro M hM h64
  apply hM
  intro x
  exact (h64 x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end

end NearFair.Compressible
