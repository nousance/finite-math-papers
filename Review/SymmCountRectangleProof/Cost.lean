module

public import Review.SymmCountRectangleProof.Core

@[expose] public section

/-! # The bit cost of the three stages -/

noncomputable section
namespace FiniteMath.SymmCount

theorem logb_inv_le {δ x ℓ : ℝ} (δ0 : 0 < δ) (x1 : 1 ≤ x) (hx : 1/x ≤ δ) (hℓ : Real.logb 2 x ≤ ℓ) :
    -Real.logb 2 δ ≤ ℓ := by
  rw [← Real.logb_inv]
  refine le_trans ?_ hℓ
  refine Real.logb_le_logb_of_le one_lt_two (inv_pos.2 δ0) ?_
  rw [inv_le_comm₀ δ0 (by linarith)]
  rwa [one_div] at hx

theorem ceil_mul_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ w) (h : v ≤ w) (_ : 0 ≤ v) :
    (⌈u⌉₊ : ℝ) * v ≤ (u+1) * w :=
  mul_le_mul (Nat.ceil_lt_add_one hu).le h ‹_› (by linarith)

theorem keepEnd_cost {δ x ℓ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (x1 : 1 ≤ x) (hx : 1/x ≤ δ)
    (hℓ : Real.logb 2 x ≤ ℓ) (ℓ1 : 1 ≤ ℓ) (m : ℕ) :
    -Real.logb 2 (keepEnd δ m) ≤ 6*ℓ + (32*m*x+1)*(3*ℓ) := by
  have h := logb_inv_le δ0 x1 hx hℓ
  have l16 : Real.logb 2 16 = 4 := by
    rw [show (16:ℝ) = 2^(4:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have l4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have l2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hp : 0 < (δ/4)^⌈2*(m:ℝ)/(δ/16)⌉₊ := by positivity
  have d0 : Real.logb 2 δ ≤ 0 := Real.logb_nonpos one_lt_two δ0.le δ1
  unfold keepEnd
  rw [Real.logb_div (by positivity) (by norm_num), Real.logb_mul (by positivity) hp.ne',
    Real.logb_pow, Real.logb_div δ0.ne' (by norm_num), Real.logb_div δ0.ne' (by norm_num), l16, l4, l2]
  have e : 2*(m:ℝ)/(δ/16) ≤ 32*m*x := by
    have : 1/δ ≤ x := by rw [div_le_iff₀ δ0]; rw [div_le_iff₀ (by linarith)] at hx; linarith
    calc 2*(m:ℝ)/(δ/16) = 32*m*(1/δ) := by field_simp; ring
      _ ≤ _ := by gcongr
  have := ceil_mul_le (u := 2*(m:ℝ)/(δ/16)) (v := 2 - Real.logb 2 δ) (w := 3*ℓ) (by positivity)
    (by linarith) (by linarith) (by linarith)
  have h3 : (2*(m:ℝ)/(δ/16)+1)*(3*ℓ) ≤ (32*m*x+1)*(3*ℓ) := by gcongr
  linarith

theorem keepDigit_cost {δ x ℓ b K : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (x1 : 1 ≤ x) (hx : 1/x ≤ δ)
    (hℓ : Real.logb 2 x ≤ ℓ) (ℓ1 : 1 ≤ ℓ) (b0 : 0 < b) (hb : 1/b ≤ 128*x^4) (k r d : ℕ) :
    -Real.logb 2 (keepDigit δ b K k r d) ≤
      15 + 8*ℓ + (256*d*x^4+1)*(3*ℓ) + (k:ℝ)*r/K := by
  have h := logb_inv_le δ0 x1 hx hℓ
  have l128 : Real.logb 2 128 = 7 := by
    rw [show (128:ℝ) = 2^(7:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have l4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have l2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hp : 0 < (δ/4)^⌈2*(d:ℝ)/b⌉₊ := by positivity
  have hr : 0 < (2:ℝ)^(-((k:ℝ)*r) / K) := Real.rpow_pos_of_pos two_pos _
  have d0 : Real.logb 2 δ ≤ 0 := Real.logb_nonpos one_lt_two δ0.le δ1
  have x0 : 0 < x := by linarith
  have hb' : -Real.logb 2 b ≤ 7 + 4*ℓ := by
    rw [← Real.logb_inv, ← one_div]
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity) hb).trans ?_
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, l128]; push_cast; linarith
  unfold keepDigit
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul b0.ne' hr.ne',
    Real.logb_rpow two_pos (by norm_num), Real.logb_div (by positivity) (by norm_num),
    Real.logb_mul b0.ne' hp.ne', Real.logb_pow, Real.logb_div δ0.ne' (by norm_num), l4, l2]
  have e : 2*(d:ℝ)/b ≤ 256*d*x^4 := by
    calc 2*(d:ℝ)/b = 2*d*(1/b) := by ring
      _ ≤ 2*d*(128*x^4) := by gcongr
      _ = _ := by ring
  have := ceil_mul_le (u := 2*(d:ℝ)/b) (v := 2 - Real.logb 2 δ) (w := 3*ℓ) (by positivity)
    (by linarith) (by linarith) (by linarith)
  have h3 : (2*(d:ℝ)/b+1)*(3*ℓ) ≤ (256*d*x^4+1)*(3*ℓ) := by gcongr
  have h4 : -((k:ℝ)*r)/K = -((k:ℝ)*r/K) := by ring
  rw [h4]
  linarith

/-- The total cost, in terms of `x = s^β`. -/
theorem total_cost {δ x ℓ s A : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (x1 : 1 ≤ x) (hx : 1/x ≤ δ)
    (hℓ : Real.logb 2 x ≤ ℓ) (ℓ1 : 1 ≤ ℓ) (hℓx : ℓ^2 ≤ x) (A0 : 0 ≤ A) (m k r d L : ℕ)
    (hL1 : 1 ≤ L) (hL2 : (L:ℝ) ≤ 2*x^3) (hm : (m:ℝ) ≤ A*s*ℓ/x^3) (hk : (k:ℝ) ≤ 5*ℓ)
    (hr : (r:ℝ) ≤ A*s) (hs : (d+1)*x^9 ≤ s) :
    -Real.logb 2 (keepEnd δ m ^ 2 * keepDigit δ (δ/(64*L)) (x^5) k r d ^ (2*L)) ≤
      (4000 + 300*A) * (s/x) := by
  have x0 : 0 < x := by linarith
  have L0 : (0:ℝ) < L := by exact_mod_cast hL1
  have b0 : 0 < δ/(64*L) := by positivity
  have hb : 1/(δ/(64*L)) ≤ 128*x^4 := by
    have : 1/δ ≤ x := by rw [div_le_iff₀ δ0]; rw [div_le_iff₀ x0] at hx; linarith
    calc 1/(δ/(64*L)) = 64*L*(1/δ) := by field_simp
      _ ≤ 64*(2*x^3)*x := by gcongr
      _ = _ := by ring
  have e1 := keepEnd_cost δ0 δ1 x1 hx hℓ ℓ1 m
  have e2 := keepDigit_cost (K := x^5) δ0 δ1 x1 hx hℓ ℓ1 b0 hb k r d
  have p1 : 0 < keepEnd δ m := by unfold keepEnd; positivity
  have p2 : 0 < keepDigit δ (δ/(64*L)) (x^5) k r d := by unfold keepDigit; positivity
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
  push_cast
  have ℓ0 : 0 < ℓ := by linarith
  have ℓx : ℓ ≤ x := by nlinarith
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  set U := s/x with hU
  have U0 : 0 < U := by positivity
  have sU : s = U*x := by rw [hU]; field_simp
  have dU : (d+1)*x^8 ≤ U := by
    rw [hU, le_div_iff₀ x0]; calc _ = (d+1)*x^9 := by ring
      _ ≤ s := hs
  have xU : x ≤ U := by
    have : x ≤ x^8 := le_self_pow₀ x1 (by norm_num)
    have h8 : 0 ≤ (d:ℝ)*x^8 := by positivity
    linarith
  have x4U : x^4 ≤ U := by
    have : x^4 ≤ x^8 := pow_le_pow_right₀ x1 (by norm_num)
    have h8 : 0 ≤ (d:ℝ)*x^8 := by positivity
    linarith
  -- the ends
  have t1 : (m:ℝ)*x*ℓ ≤ A*U := by
    calc (m:ℝ)*x*ℓ ≤ (A*s*ℓ/x^3)*x*ℓ := by gcongr
      _ = A*U*(ℓ^2/x) := by rw [sU]; field_simp
      _ ≤ A*U*1 := by gcongr; rw [div_le_one x0]; exact hℓx
      _ = _ := mul_one _
  -- the digits
  have t2 : (L:ℝ)*(15+8*ℓ+3*ℓ) ≤ 52*U := by
    calc _ ≤ (2*x^3)*(15*ℓ+8*ℓ+3*ℓ) := by gcongr; linarith
      _ = 52*(x^3*ℓ) := by ring
      _ ≤ 52*(x^3*x) := by gcongr
      _ = 52*x^4 := by ring
      _ ≤ _ := by gcongr
  have t3 : (L:ℝ)*(256*d*x^4*(3*ℓ)) ≤ 1536*U := by
    calc _ ≤ (2*x^3)*(256*d*x^4*(3*x)) := by gcongr
      _ = 1536*(d*x^8) := by ring
      _ ≤ 1536*U := by gcongr; nlinarith [pow_pos x0 8]
  have t4 : (L:ℝ)*((k:ℝ)*r/x^5) ≤ 10*A*U := by
    calc _ ≤ (2*x^3)*((5*ℓ)*(A*s)/x^5) := by gcongr
      _ = 10*A*U*(ℓ/x) := by rw [sU]; field_simp; ring
      _ ≤ 10*A*U*1 := by gcongr; rw [div_le_one x0]; exact ℓx
      _ = _ := mul_one _
  have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ 2*L)
  have ℓU : ℓ ≤ U := ℓx.trans xU
  nlinarith [mul_nonneg A0 U0.le]

end FiniteMath.SymmCount
