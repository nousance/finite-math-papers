module

public import Review.SymmBlockProof.ArrayFinal

@[expose] public section

/-! # The estimates of §7.7 and Appendix A.1 as probabilities -/

noncomputable section
namespace FiniteMath.SymmBlock
open Finset Module Matrix
open scoped Classical

theorem two_cubes_prob (v : ℕ) (M N : Matrix (Fin v) (Fin v) ℚ) (hM : IsUnit M) (hN : IsUnit N)
    (e : Fin v → ℚ) (S : Finset (Fin v → ℚ)) (hS : S.card = 2^v) :
    ((univ.filter fun p : (Fin v → Bool) × (Fin v → Bool) =>
        val p.1 ᵥ* M + val p.2 ᵥ* N + e ∈ S).card : ℝ) /
      (Fintype.card ((Fin v → Bool) × (Fin v → Bool)) : ℝ) ≤ (3/4:ℝ)^((v:ℝ)/2) := by
  have h := two_cubes (ι := Fin v) M.vecMulLinear N.vecMulLinear (vecMul_injective_of_isUnit hM)
    (vecMul_injective_of_isUnit hN) e S (by rw [hS, Fintype.card_fin])
  rw [Fintype.card_fin] at h
  set c := (univ.filter fun p : (Fin v → Bool) × (Fin v → Bool) =>
        val p.1 ᵥ* M + val p.2 ᵥ* N + e ∈ S).card with hc
  have h' : (c:ℝ)^2 ≤ 12^v := by
    have h2 : c^2 ≤ 12^v := by
      refine le_trans (le_of_eq ?_) h
      rw [hc]; congr
    exact_mod_cast h2
  have ct : (Fintype.card ((Fin v → Bool) × (Fin v → Bool)) : ℝ) = 4^v := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]; norm_num
  rw [ct]
  have p1 : (0:ℝ) ≤ (3/4:ℝ)^((v:ℝ)/2) := by positivity
  refine le_of_sq_le_sq ?_ p1
  have e1 : ((3/4:ℝ)^((v:ℝ)/2))^2 = (3/4)^v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  rw [e1, div_pow, div_le_iff₀ (by positivity)]
  refine h'.trans (le_of_eq ?_)
  rw [← pow_mul, mul_comm v 2, pow_mul, ← mul_pow]; norm_num

theorem two_arrays_prob_sharp {v h : ℕ} (hv : 1 ≤ v) {z b : ℝ} (D : Matrix (Fin h) (Fin v) ℚ)
    (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hCD : (v:ℝ) - b ≤ min (C.rank:ℝ) D.rank) (hB : (B.rank:ℝ) ≤ b)
    (hS : (2:ℝ)^(-z) ≤ ((univ.filter fun p => Binary (test D C B A p)).card : ℝ) /
      (Fintype.card ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) : ℝ)) :
    (v:ℝ)^2 ≤ 64*v*b + 2048*z := by
  refine two_arrays_sharp hv D C B A (hCD.trans (min_le_left _ _)) (hCD.trans (min_le_right _ _)) hB ?_
  have ct : (Fintype.card ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) : ℝ) =
      (2:ℝ)^(2*(v*h):ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul,
      ← pow_add]
    push_cast
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [ct, le_div_iff₀ (by positivity), ← Real.rpow_add (by norm_num)] at hS
  refine le_trans (le_of_eq ?_) hS
  congr 1; ring

theorem two_arrays_prob {v h : ℕ} (hv : 1 ≤ v) {z b : ℝ} (D : Matrix (Fin h) (Fin v) ℚ)
    (C : Matrix (Fin v) (Fin h) ℚ) (B : Matrix (Fin h) (Fin h) ℚ) (A : Matrix (Fin v) (Fin v) ℚ)
    (hCD : (v:ℝ) - b ≤ min (C.rank:ℝ) D.rank) (hB : (B.rank:ℝ) ≤ b)
    (hS : (2:ℝ)^(-z) ≤ ((univ.filter fun p => Binary (test D C B A p)).card : ℝ) /
      (Fintype.card ((Fin v → Fin h → Bool) × (Fin h → Fin v → Bool)) : ℝ)) :
    (v:ℝ)^2 ≤ 128*v*b + 4096*z := by
  have half := two_arrays_prob_sharp hv D C B A hCD hB hS
  linarith only [half, sq_nonneg (v:ℝ)]

end FiniteMath.SymmBlock
