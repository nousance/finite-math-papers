module

public import Review.LawConstantsProof.Numbers

/-! The nine bounds from the inequalities between logarithms. -/

@[expose] public section
noncomputable section
namespace JSS.Constants.Facts

open Real

variable {ℓ κ δ τ β θ e₀ b : ℝ} {L T C A n k m j J : ℕ} {Q p : ℝ}

theorem qn (hQ : Q = exp ℓ) (N : ℕ) : Q^N = exp (N*ℓ) := by rw [hQ,← exp_natCast_mul]
theorem qr (hQ : Q = exp ℓ) (x : ℝ) : Q^x = exp (x*ℓ) := by rw [hQ,← exp_mul,mul_comm]
theorem pn (hp : p = exp (-(κ*ℓ))) (N : ℕ) : p^N = exp (N*(-(κ*ℓ))) := by rw [hp,← exp_natCast_mul]
theorem pr (hp : p = exp (-(κ*ℓ))) (x : ℝ) : p^x = exp (x*(-(κ*ℓ))) := by rw [hp,← exp_mul,mul_comm]
theorem two_exp : (2:ℝ) = exp (log 2) := (exp_log (by norm_num)).symm

variable (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) (hQ : Q = exp ℓ) (hp : p = exp (-(κ*ℓ)))
include F

theorem b1' : β*n/2 ≤ m ∧ (m:ℝ) ≤ β*n ∧ κ*β*n/4 ≤ j ∧ 1 ≤ κ*β*n/4 ∧ 1 ≤ n-k-2*m ∧ (k:ℝ) ≤ τ*n/2 ∧
    (k:ℝ) ≤ δ*n/4 :=
  ⟨F.m3,F.m1,F.j3,by linarith [F.n1],by have := F.size; omega,F.kτ,F.kδ⟩

include hQ

theorem b2 : Q^(L*k)*(2:ℝ)^(-(τ*m/8)) ≤ 1/2 := by
  have h2 : (2:ℝ)^(-(τ*m/8)) = exp (log 2*(-(τ*m/8))) := by
    rw [rpow_def_of_pos (by norm_num)]
  rw [qn hQ,h2,← exp_add]
  refine (exp_le_exp.mpr F.two).trans (le_of_eq ?_)
  rw [exp_neg,exp_log (by norm_num),one_div]

include hp

theorem b3' : Q^(J*k) ≤ p^(-((1-δ)*n)) := by
  rw [qn hQ,pr hp]
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right F.J1 F.ℓ0.le
  push_cast
  nlinarith

omit hp in
theorem b3 : L ≤ J ∧ J*k ≤ n := ⟨F.LJ,by exact_mod_cast F.Jn⟩

theorem b4 (g : ℝ) (hg : 1 ≤ g) (hg' : g ≤ Q^(J*k)) : 2*Q^j*p^(n-k-2*m) ≤ Q^(C*k)/g := by
  have h1 : 2*Q^j*p^(n-k-2*m) ≤ exp (-((1-δ)*n*(κ*ℓ))) := by
    rw [qn hQ,pn hp]
    nth_rewrite 1 [two_exp]
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr F.four
  have h2 : g ≤ exp ((1-δ)*n*(κ*ℓ)) := by
    refine (hg'.trans (F.b3' hQ hp)).trans (le_of_eq ?_)
    rw [pr hp]; congr 1; ring
  have h3 : 1 ≤ Q^(C*k) := by
    rw [qn hQ]
    exact one_le_exp (mul_nonneg (Nat.cast_nonneg _) F.ℓ0.le)
  rw [le_div_iff₀ (by linarith)]
  calc _ ≤ exp (-((1-δ)*n*(κ*ℓ)))*exp ((1-δ)*n*(κ*ℓ)) := mul_le_mul h1 h2 (by linarith) (exp_pos _).le
    _ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    _ ≤ _ := h3

theorem b5 : 2*Q^j*p^m ≤ e₀*(Q^(C*k))⁻¹ := by
  have he : e₀ = exp (log e₀) := (exp_log F.e0).symm
  have h := F.five
  rw [log_div (by norm_num) F.e0.ne'] at h
  rw [qn hQ,qn hQ,pn hp]
  nth_rewrite 1 [two_exp]
  nth_rewrite 1 [he]
  rw [← exp_neg,← exp_add,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  linarith

omit hp in
theorem b6 : Q^(n*k)*((2*Q^(-((C:ℝ)*k)))^j + (2*(e₀^3)⁻¹*Q^((2*(C:ℝ) - 2*A)*k))^j) ≤ Q^(-(20*(n:ℝ)*k)) := by
  have t1 : (2*Q^(-((C:ℝ)*k)))^j ≤ exp (-(22*n*k*ℓ)) := by
    rw [qr hQ]
    nth_rewrite 1 [two_exp]
    rw [← exp_add,← exp_natCast_mul]
    exact exp_le_exp.mpr F.six1
  have he : (e₀^3)⁻¹ = exp (3*log (1/e₀)) := by
    have h : (3:ℝ) = ((3:ℕ):ℝ) := by norm_num
    rw [h,exp_natCast_mul,exp_log (by have := F.e0; positivity),one_div,inv_pow]
  have t2 : (2*(e₀^3)⁻¹*Q^((2*(C:ℝ) - 2*A)*k))^j ≤ exp (-(22*n*k*ℓ)) := by
    rw [qr hQ,he]
    nth_rewrite 1 [two_exp]
    rw [← exp_add,← exp_add,← exp_natCast_mul]
    exact exp_le_exp.mpr F.six2
  rw [qn hQ,qr hQ (-(20*(n:ℝ)*k))]
  calc _ ≤ exp ((n*k : ℕ)*ℓ)*(exp (-(22*n*k*ℓ)) + exp (-(22*n*k*ℓ))) :=
        mul_le_mul_of_nonneg_left (add_le_add t1 t2) (exp_pos _).le
    _ = exp (log 2 + (n*k:ℝ)*ℓ + -(22*n*k*ℓ)) := by
        rw [exp_add,exp_add,exp_log (by norm_num)]
        push_cast
        ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have := F.six
      linarith

omit hp in
theorem b7 : b^(τ*m/8) ≤ Q^(-((A:ℝ)*k)) := by
  rw [qr hQ,rpow_def_of_pos F.b0]
  exact exp_le_exp.mpr F.seven

omit hp in
theorem b8 : Q^(2*A*k*T)*(2*(Q^L)⁻¹)^m ≤ Q^(-(11*(n:ℝ))) := by
  rw [qn hQ,qn hQ,qr hQ]
  nth_rewrite 1 [two_exp]
  rw [← exp_neg,← exp_add,← exp_natCast_mul,← exp_add]
  apply exp_le_exp.mpr
  have := F.eight
  linarith

omit hQ in
theorem b9a : (1+θ)^n ≤ p^(-(δ*n)) := by
  have h : 1+θ = exp (log (1+θ)) := (exp_log (by linarith [F.θ0])).symm
  rw [h,← exp_natCast_mul,pr hp]
  apply exp_le_exp.mpr
  have := F.nine1
  linarith

theorem b9b : Q^(k^2) ≤ p^(-(δ*n*k)) := by
  rw [qn hQ,pr hp]
  apply exp_le_exp.mpr
  have := F.nine2
  linarith

omit hQ in
theorem b9c : 8*(n:ℝ)^k*((J:ℝ)+1)^k ≤ p^(-(δ*n*k)) := by
  rw [pr hp]
  refine F.nine3.trans (le_of_eq ?_)
  congr 1; ring

theorem b9d : 4*(n:ℝ)^k*Q^(-(17*(n:ℝ)*k)) ≤ p^(n*k) := by
  rw [qr hQ,pn hp]
  calc _ ≤ exp (16*n*k*ℓ)*exp (-(17*(n:ℝ)*k)*ℓ) := mul_le_mul_of_nonneg_right F.nine4 (exp_pos _).le
    _ = exp (-(n*k*ℓ)) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      push_cast
      have h1 : (0:ℝ) ≤ n*k*ℓ := mul_nonneg (by positivity) F.ℓ0.le
      have h2 := mul_le_mul_of_nonneg_right F.κ1 h1
      nlinarith

end JSS.Constants.Facts
