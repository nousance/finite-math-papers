module

public import Review.ExpansionProof.ConverseHSWDyadic
public import Review.ExpansionProof.ConverseHSWLevel
public import Review.NearFair.Analytic.Kernel

@[expose] public section

/-!
# Removing the large-threshold event

The target dimension and the row deficit are fixed before choosing M.
Their exponential factors are absorbed by the arbitrary saving in the
cardinality of the HSW centers.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse.HSW

open Filter Tikhomirov Tikhomirov.TheoremA _root_.RareZero _root_.RareZero.Projection
open _root_.NearFair.Rectangular (lattice_tensor_product_le spectral_term_le)
open FiniteMath.NearFair.Analytic (exists_mul_exp_neg_le)

variable {m n N j : ℕ} {A B M T α ν : ℝ}

private theorem cell_cost (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hmn : m ≤ n) (hdef : n-m ≤ j) (hNT : (N:ℝ) * T ≤ 1) (hN : (N:ℝ) ≤ 2^n) :
    (Real.exp (-(M*n)) * (A*N)^n) * (B*T)^m ≤
      (A * max 1 B * 2^j * Real.exp (-M))^n := by
  rw [mul_assoc, show -(M*(n:ℝ)) = (n:ℝ)*(-M) by ring, Real.exp_natCast_mul,
    mul_comm _ (Real.exp (-M)), mul_pow (Real.exp (-M))]
  exact mul_le_mul_of_nonneg_left (lattice_tensor_product_le hA hB hT hmn hdef hNT hN)
    (by positivity)

private theorem norm_cost {q : ℝ} (hq : 0 < q) :
    ∃ K : ℝ, 1 ≤ K ∧ 81 * Real.exp (-(K^2/16)) ≤ q := by
  obtain ⟨E, hE, he⟩ := exists_mul_exp_neg_le (B := 81) hq
  refine ⟨4*E, by linarith, ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith : -((4*E)^2/16) ≤ -E))
    (by norm_num : (0:ℝ) ≤ 81)).trans he

private theorem scale_top (hn : 16 ≤ n) (hν : 0 ≤ ν) :
    ν / Real.sqrt n ≤ ν/4 := by
  have h4 : (4:ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  exact div_le_div_of_nonneg_left hν (by norm_num) h4

/-- The probability of an incompressible normal with large threshold is
bounded by every positive exponential base, uniformly over V. -/
theorem threshold (h : HSWCover) (hα : 0 < α) (hα' : α ≤ 1/4) (hν : 0 < ν) (hν' : ν ≤ 1/2) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j k : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n → n-m ≤ j →
        ∀ V : Target m, Module.finrank ℝ V ≤ k →
          Tikhomirov.prob (ternaryMat 0 m n) (high V α ν L) ≤ ξ^n := by
  obtain ⟨L, C, hL, hC, hcover⟩ := h α ν hα hα' hν hν'
  refine ⟨L, hL, ?_⟩
  intro j k ξ hξ
  obtain ⟨q, hq, hqξ⟩ := exists_between hξ
  obtain ⟨K, hK, hspec⟩ := norm_cost hq
  let A := C * 4^k
  let B := tensorBase K * L
  have hA : 0 ≤ A := mul_nonneg (zero_le_one.trans hC) (by positivity)
  have hB : 0 ≤ B := mul_nonneg (tensorBase_pos (zero_lt_one.trans_le hK)).le
    (zero_le_one.trans hL)
  obtain ⟨M, hM, hcost⟩ := exists_mul_exp_neg_le (B := A * max 1 B * 2^j) hq
  obtain ⟨N, hN⟩ := exists_poly_mul_pow_le hq hqξ 2
  filter_upwards [hcover M hM, eventually_ge_atTop (16 + 2*j), eventually_ge_atTop N]
    with n hn hn' hnN m hmn hdef V hV
  obtain ⟨hthr, hlevel⟩ := hn
  have htop := scale_top (n := n) (by omega) hν.le
  have hsum : ((n:ℝ)+1) * (q^n + q^n) ≤ ξ^n := by
    refine le_trans ?_ (hN n hnN)
    rw [← two_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq.le _)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine (high_bound V (by positivity) (htop.trans (by linarith)) hthr ?_).trans hsum
  intro T hT hT'
  have ht := (cutoff_pos n).trans_le hT
  obtain ⟨hnt, hcap, htwo⟩ := scale_cap hν.le (by linarith) hT
  have hcenters := hlevel T ht (hT'.trans htop) hcap
  refine (level_bound (by omega) (by omega) hK hL ((half_pow_le n).trans hT)
    hcenters V hV).trans ?_
  exact add_le_add ((spectral_term_le hmn).trans (pow_le_pow_left₀ (by positivity) hspec _))
    ((cell_cost hA hB ht.le hmn hdef hnt htwo).trans
      (pow_le_pow_left₀ (by positivity) hcost _))

end FiniteMath.Boundary.Converse.HSW
end
