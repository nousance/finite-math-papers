module

public import Review.RareZero.Mask.Basic
public import Review.RareZero.Spectral
public import Review.RareZero.Tensorization

@[expose] public section

/-! # The actual ternary matrix law and its analytic bounds -/

namespace RareZero

open Finset Tikhomirov

noncomputable section

def ternaryMat (ρ : ℝ) (m n : ℕ) : (Fin m → Fin n → Option Bool) → ℝ :=
  FiniteMath.RareZero.matrixLaw (ternary ρ) (Fin m) (Fin n)

def ternaryRealMat {m n : ℕ} (M : Fin m → Fin n → Option Bool) :
    Matrix (Fin m) (Fin n) ℝ := FiniteMath.RareZero.valueMatrix ternaryValue M

theorem isLaw_ternaryMat {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m n : ℕ) :
    IsLaw (ternaryMat ρ m n) :=
  FiniteMath.RareZero.isLaw_matrixLaw (isLaw_ternary hρ0 hρ1) (Fin m) (Fin n)

theorem ternaryRealMat_mulVec {m n : ℕ} (M : Fin m → Fin n → Option Bool)
    (x : Fin n → ℝ) (i : Fin m) :
    (ternaryRealMat M).mulVec x i = ternarySum x (M i) := rfl

/-- Free-constant spectral estimate uniform on the entire ternary interval. -/
theorem ternary_spectral_bad_le {ρ K : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hK : 0 ≤ K) (m n : ℕ) :
    prob (ternaryMat ρ m n)
      (fun M => ¬ ∀ x : Fin n → ℝ,
        l2norm ((ternaryRealMat M).mulVec x) ≤ K * Real.sqrt n * l2norm x) ≤
      (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 * n / 16)) :=
  FiniteMath.RareZero.spectral_bad_le (isLaw_ternary hρ0 hρ1)
    (expect_ternaryValue ρ) abs_ternaryValue_le_one hK m n

/-- The corrected net-vector estimate for the actual ternary product law. -/
theorem ternary_rounded_net_tensorization {m n : ℕ} {ρ B Cb L T : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hn : 1 ≤ n) (hnm : n ≤ 4 * m)
    (hB : 1 ≤ B) (hCb : 0 < Cb) (hL : 0 < L) (hT : 0 < T)
    (y : Fin n → ℝ)
    (hsmall : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (ternaryVec ρ (Fin n)) (fun a => |ternarySum y a| ≤ t) ≤
        Cb * L * T * t / Real.sqrt n) :
    prob (ternaryMat ρ m n)
      (fun M => l2norm ((ternaryRealMat M).mulVec y) ≤ B * n) ≤
        (max 1 (6 * Real.exp 1 * B * Cb * L) * T) ^ m :=
  FiniteMath.RareZero.rounded_net_tensorization
    (isLaw_ternaryVec hρ0 hρ1 (Fin n)) (ternarySum y) hn hnm hB hCb hL hT hsmall

theorem exp_neg_sixteen_le : Real.exp (-16) ≤ 1 / (4 * (9 : ℝ) ^ 4) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (4 * (9 : ℝ) ^ 4) ≤ Real.exp 16 := by
    calc (4 * (9 : ℝ) ^ 4) ≤ 2 ^ 16 := by norm_num
      _ ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
      _ = Real.exp 16 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hpow

/-- The absolute `4⁻ⁿ` norm event used in the compressible estimates,
with explicit norm constant16 and both dimensions at most2n. -/
theorem ternary_spectral_small_dimensions {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r c n : ℕ) (hr : r ≤ 2 * n) (hc : c ≤ 2 * n) :
    prob (ternaryMat ρ r c)
      (fun M => ¬ ∀ x : Fin c → ℝ,
        l2norm ((ternaryRealMat M).mulVec x) ≤ 16 * Real.sqrt n * l2norm x) ≤
      (1 / 4 : ℝ) ^ n := by
  have hs := FiniteMath.RareZero.spectral_event (isLaw_ternary hρ0 hρ1)
    (expect_ternaryValue ρ) abs_ternaryValue_le_one r c
    (K := 8 * Real.sqrt n) (by positivity)
  have he : (8 * Real.sqrt (n : ℝ)) ^ 2 / 4 = n * 16 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  rw [he] at hs
  have he' : Real.exp (-((n : ℝ) * 16)) = Real.exp (-16) ^ n := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [he'] at hs
  have hnumeric : (9 : ℝ) ^ c * 9 ^ r * Real.exp (-16) ^ n ≤ (1 / 4) ^ n := by
    have hp : (9 : ℝ) ^ c * 9 ^ r ≤ 9 ^ (2 * n) * 9 ^ (2 * n) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hc)
        (pow_le_pow_right₀ (by norm_num) hr) (by positivity) (by positivity)
    calc (9 : ℝ) ^ c * 9 ^ r * Real.exp (-16) ^ n
        ≤ 9 ^ (2 * n) * 9 ^ (2 * n) * (1 / (4 * (9 : ℝ) ^ 4)) ^ n :=
          mul_le_mul hp (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_sixteen_le n)
            (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) ^ n := by
        rw [pow_mul, ← mul_pow, ← mul_pow]; norm_num
  have hlaw := isLaw_ternaryMat hρ0 hρ1 r c
  have hmono : prob (ternaryMat ρ r c)
      (fun M => ∀ x : EuclideanSpace ℝ (Fin c),
        ‖Matrix.toEuclideanLin (ternaryRealMat M) x‖ ≤ 2 * (8 * Real.sqrt n) * ‖x‖) ≤
      prob (ternaryMat ρ r c) (fun M => ∀ x : Fin c → ℝ,
        l2norm ((ternaryRealMat M).mulVec x) ≤ 16 * Real.sqrt n * l2norm x) := by
    refine prob_mono hlaw.nonneg fun M hM x => ?_
    have h := hM (WithLp.toLp 2 x)
    rw [Tikhomirov.Compressible.l2norm_mulVec_eq, Tikhomirov.Compressible.l2norm_eq_norm]
    convert h using 1; ring
  rw [hlaw.prob_not]
  have hs' := hs.trans hmono
  linarith only [hs', hnumeric]

end
end RareZero
