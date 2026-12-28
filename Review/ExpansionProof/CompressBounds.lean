module

public import Review.ExpansionProof.CompressNets

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

def Op (K : ℝ) (A : Block m l) : Prop :=
  ∀ x, l2norm ((ternaryRealMat A).mulVec x) ≤ K * Real.sqrt m * l2norm x

theorem norm_choice (hT : 0 ≤ T) {z : ℝ} (hz : 0 < z) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ m l : ℕ, l ≤ 2*m → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1 → m * δ^2 ≤ T →
        prob (arr ρ δ m l) (fun A => ¬Op K A) ≤ z^m := by
  obtain ⟨S, hS, hsave⟩ := FiniteMath.NearFair.Analytic.exists_mul_exp_neg_le
    (B := (9:ℝ)^3 * Real.exp (4*T)^2) (sq_pos_of_pos hz)
  let K := 4*S
  have hK : 1 ≤ K := by unfold K; linarith
  have hSaving : (9:ℝ)^3 * Real.exp (4*T)^2 * Real.exp (-(K^2/16)) ≤ z^2 := by
    apply le_trans _ hsave
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    unfold K
    nlinarith
  refine ⟨K, hK, ?_⟩
  intro m l hl ρ δ hρ hρ' ht
  have hspec := ternary_spectral_bad_le hρ hρ' (show 0 ≤ K by linarith) l m
  have he : 1 ≤ Real.exp (4*T) := Real.one_le_exp (by linarith)
  apply le_of_sq_le_sq _ (pow_nonneg hz.le m)
  refine (arr_comparison hρ hρ' ht _).trans ?_
  calc
    _ ≤ (9^m * (9:ℝ)^(2*m) * Real.exp (-(K^2*m/16))) * Real.exp (4*T)^(2*m) := by
      apply mul_le_mul _ (pow_le_pow_right₀ he hl) (by positivity) (by positivity)
      exact hspec.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
        (by positivity))
    _ = ((9:ℝ)^3 * Real.exp (4*T)^2 * Real.exp (-(K^2/16)))^m := by
      rw [show -(K^2*(m:ℝ)/16) = (m:ℝ) * (-(K^2/16)) by ring, Real.exp_natCast_mul]
      rw [mul_pow, mul_pow, pow_mul, pow_mul, ← mul_pow,
        show (9:ℝ)*9^2 = 9^3 by norm_num]
      ring
    _ ≤ (z^2)^m := pow_le_pow_left₀ (by positivity) hSaving m
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Uniformly absorb a constant factor and a bounded deficit. -/
theorem absorb {a z C B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hB : 0 < B)
    (hz : B*a < z) (hC : 0 ≤ C) (J : ℕ) :
    ∃ N : ℕ, ∀ m l : ℕ, N ≤ m → m ≤ l+J → C * B^m * a^l ≤ z^m := by
  obtain ⟨N,hN⟩ := TheoremA.exists_poly_mul_pow_le (mul_pos hB ha) hz (C / a^J)
  refine ⟨N, ?_⟩
  intro m l hm hl
  have hpow : a^l ≤ a^m / a^J := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one ha.le ha' hl
  calc
    _ ≤ C * B^m * (a^m / a^J) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C / a^J * (B*a)^m := by rw [mul_pow]; ring
    _ ≤ _ := by
      refine le_trans ?_ (hN m hm)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (by positivity)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])

theorem bias_small {p : ℝ} (hp : 1/2 < p) (T : ℝ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ δ : ℝ, m * δ^2 ≤ T → 1/2 + |δ| ≤ p := by
  obtain ⟨N,hN⟩ := exists_nat_gt (T / (p-1/2)^2)
  have hg : 0 < p-1/2 := by linarith
  rw [div_lt_iff₀ (by positivity)] at hN
  refine ⟨N, ?_⟩
  intro m hm δ hδ
  have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (N:ℝ) ≤ m) (sq_nonneg (p-1/2))
  by_contra! he
  have h' := pow_le_pow_left₀ hg.le (show p-1/2 ≤ |δ| by linarith) 2
  rw [sq_abs] at h'
  exact (not_lt.mpr hδ) (hN.trans_le (hs.trans
    (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg m))))

end FiniteMath.Review.Compression
end
