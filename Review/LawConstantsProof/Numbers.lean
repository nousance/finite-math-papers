module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The nine bounds of Section 18.1. All powers are written as exponentials, so
each bound becomes a linear inequality between logarithms. -/

@[expose] public section
noncomputable section
namespace JSS.Constants

open Filter

/-- The inequalities between the numbers for one size `n` and one corank `k`. Here `ℓ = log q`, `μ = log (1/p)`. -/
structure Facts (ℓ κ δ τ β θ e₀ b : ℝ) (L T C A n k m j J : ℕ) : Prop where
  hℓ : Real.log 2 ≤ ℓ
  κ0 : 0 < κ
  κ1 : κ ≤ 1
  δ0 : 0 < δ
  δ1 : δ ≤ 1/8
  τ0 : 0 < τ
  τ1 : τ ≤ 1/2
  hβ : β = δ/8
  θ0 : 0 < θ
  θ1 : θ ≤ δ * (κ * ℓ)
  θ2 : θ ≤ 1/2
  he : e₀ = θ/2
  b0 : 0 < b
  b1 : b < 1
  hL : 13/β ≤ (L:ℝ) - 1
  hC : 88/(κ*β) ≤ (C:ℝ) - 1
  hA : 44/(κ*β) + 2*(Real.log (1/e₀)/ℓ) ≤ (A:ℝ) - C - 1
  k1 : (1:ℝ) ≤ k
  kδ : (k:ℝ) ≤ δ*n/4
  kδκ : (k:ℝ) ≤ δ*κ*n
  kτ : (k:ℝ) ≤ τ*n/2
  kL : ((L:ℝ)+1)*k ≤ (1-δ)*κ*n
  kL2 : 32*L*k*ℓ ≤ τ*β*n*Real.log 2
  kC : 8*C*k ≤ κ*β*n
  kA : 32*A*k*ℓ ≤ τ*β*n*Real.log (1/b)
  kT : 2*(A:ℝ)*T*k ≤ n
  m1 : (m:ℝ) ≤ β*n
  m2 : β*n - 1 ≤ m
  j1 : (j:ℝ) ≤ κ*m/2
  j2 : κ*m/2 - 1 ≤ j
  J1 : (J:ℝ)*k ≤ (1-δ)*κ*n
  J2 : (1-δ)*κ*n < ((J:ℝ)+1)*k
  n1 : 6 ≤ κ*β*n
  n2 : 32 ≤ τ*β*n
  n4 : Real.log 2 ≤ 7/16*δ*n*(κ*ℓ)
  n5 : Real.log (2/e₀) ≤ κ*β*n/8*ℓ
  n8 : (L:ℝ) ≤ n
  n9 : Real.log (8*n*(n+1)) ≤ δ*n*(κ*ℓ)

namespace Facts

variable {ℓ κ δ τ β θ e₀ b : ℝ} {L T C A n k m j J : ℕ}

theorem ℓ0 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : 0 < ℓ :=
  (Real.log_pos (by norm_num)).trans_le F.hℓ

theorem β0 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : 0 < β := by
  rw [F.hβ]; have := F.δ0; positivity

theorem n0 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : (0:ℝ) < n := by
  have h1 := F.kδ
  have h2 := F.k1
  have h3 := F.δ0
  by_contra h
  have : δ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3.le (not_lt.mp h)
  linarith

theorem e0 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : 0 < e₀ := by
  rw [F.he]; have := F.θ0; positivity

theorem m3 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : β*n/2 ≤ m := by
  have h1 := F.n1
  have h2 := F.m2
  have h3 : κ*β*n ≤ β*n := by
    have := F.β0; have := F.n0; have := F.κ1
    have h : 0 ≤ β*n := by positivity
    nlinarith
  linarith

theorem j3 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : κ*β*n/4 ≤ j := by
  have h1 := F.n1
  have h2 := F.j2
  have h3 : κ*(β*n - 1) ≤ κ*m := mul_le_mul_of_nonneg_left F.m2 F.κ0.le
  have h4 := F.κ1
  have h5 : κ*(β*n-1) = κ*β*n - κ := by ring
  linarith

theorem j0 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : 1 ≤ j := by
  have h1 := F.n1
  have h2 := F.j3
  have h3 : (0:ℝ) < j := by linarith
  exact_mod_cast h3

theorem size (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : k + 2*m + 1 ≤ n := by
  have h1 := F.kδ
  have h2 := F.m1
  have h3 := F.k1
  have h4 := F.δ1
  have h5 := F.δ0
  have h6 := F.n0
  have hβ := F.hβ
  have h7 : δ*n ≤ 1/8*n := mul_le_mul_of_nonneg_right h4 h6.le
  have h8 : β*n = δ*n/8 := by rw [hβ]; ring
  have : (k:ℝ) + 2*m + 1 ≤ n := by linarith
  exact_mod_cast this

/-- The logarithm of `2 q^j p^d` for `d ≥ m`. -/
theorem jm (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : j*ℓ ≤ κ*m/2*ℓ :=
  mul_le_mul_of_nonneg_right F.j1 F.ℓ0.le

theorem two (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    ((L*k : ℕ):ℝ)*ℓ + Real.log 2 * -(τ*m/8) ≤ -Real.log 2 := by
  have h1 := F.kL2
  have h2 := F.m3
  have h3 := F.n2
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : τ*(β*n/2) ≤ τ*m := mul_le_mul_of_nonneg_left h2 F.τ0.le
  have h6 : Real.log 2*(τ*β*n/32 + 1) ≤ Real.log 2*(τ*m/8) := mul_le_mul_of_nonneg_left (by linarith) h4.le
  push_cast
  linarith

theorem four (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    Real.log 2 + j*ℓ + ((n-k-2*m : ℕ):ℝ)*(-(κ*ℓ)) ≤ -((1-δ)*n*(κ*ℓ)) := by
  have h1 := F.size
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  have h2 := F.jm
  have h3 := F.n4
  have h4 : 0 < κ*ℓ := mul_pos F.κ0 F.ℓ0
  have h5 : 7/16*δ*n ≤ δ*n - k - 5*m/2 := by
    have := F.kδ
    have := F.m1
    have : β*n = δ*n/8 := by rw [F.hβ]; ring
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 h4.le
  nlinarith

theorem five (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    Real.log (2/e₀) + j*ℓ + m*(-(κ*ℓ)) ≤ -(((C*k : ℕ):ℝ)*ℓ) := by
  have h1 := F.n5
  have h2 := F.jm
  have h3 := mul_le_mul_of_nonneg_right F.kC F.ℓ0.le
  have h4 := mul_le_mul_of_nonneg_left F.m3 (mul_pos F.κ0 F.ℓ0).le
  push_cast
  nlinarith

theorem hℓ2 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : Real.log 2/ℓ ≤ 1 := by
  rw [div_le_one F.ℓ0]; exact F.hℓ

/-- Each of the two terms of the sixth bound. -/
theorem six_term (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) {E : ℝ} (hE : 88/(κ*β) ≤ E) :
    (j:ℝ)*(-(E*k*ℓ)) ≤ -(22*n*k*ℓ) := by
  have h1 := F.j3
  have hκβ : 0 < κ*β := mul_pos F.κ0 F.β0
  have hk := F.k1
  have hkℓ : 0 ≤ k*ℓ := mul_nonneg (by linarith) F.ℓ0.le
  have h2 : 0 ≤ 88/(κ*β) := by positivity
  have h3 : 22*(n:ℝ) ≤ j*E := by
    calc 22*(n:ℝ) = κ*β*n/4*(88/(κ*β)) := by
            have := F.κ0.ne'
            have := F.β0.ne'
            field_simp
            ring
      _ ≤ j*E := mul_le_mul h1 hE h2 (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_right h3 hkℓ
  nlinarith

theorem six1 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    (j:ℝ)*(Real.log 2 + -((C:ℝ)*k)*ℓ) ≤ -(22*n*k*ℓ) := by
  refine le_trans ?_ (F.six_term F.hC)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 := F.hℓ
  have h2 : ℓ ≤ k*ℓ := le_mul_of_one_le_left F.ℓ0.le F.k1
  nlinarith

theorem six2 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    (j:ℝ)*(Real.log 2 + 3*Real.log (1/e₀) + (2*(C:ℝ) - 2*A)*k*ℓ) ≤ -(22*n*k*ℓ) := by
  have he : 0 ≤ Real.log (1/e₀) := by
    apply Real.log_nonneg
    rw [one_le_div F.e0,F.he]
    have := F.θ2
    linarith
  have h0 : Real.log (1/e₀) = Real.log (1/e₀)/ℓ*ℓ := by field_simp [F.ℓ0.ne']
  refine le_trans ?_ (F.six_term (E := 2*A - 2*C - 1 - 3*(Real.log (1/e₀)/ℓ)) ?_)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h1 := F.hℓ
    have h2 : ℓ ≤ k*ℓ := le_mul_of_one_le_left F.ℓ0.le F.k1
    have h3 : Real.log (1/e₀) ≤ Real.log (1/e₀)/ℓ*(k*ℓ) := by
      calc _ = Real.log (1/e₀)/ℓ*ℓ := h0
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg he F.ℓ0.le)
    nlinarith
  · have h1 := F.hA
    have h2 : 0 ≤ Real.log (1/e₀)/ℓ := div_nonneg he F.ℓ0.le
    have h3 : 88/(κ*β) = 2*(44/(κ*β)) := by ring
    linarith

theorem six (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    Real.log 2 + (n*k : ℝ)*ℓ + -(22*n*k*ℓ) ≤ -(20*n*k)*ℓ := by
  have h1 := F.hℓ
  have h2 : (1:ℝ) ≤ n := by
    have := F.size
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have h3 : ℓ ≤ n*k*ℓ := by
    have : (1:ℝ) ≤ n*k := by have := F.k1; nlinarith
    exact le_mul_of_one_le_left F.ℓ0.le this
  nlinarith

theorem seven (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    Real.log b*(τ*m/8) ≤ -((A:ℝ)*k)*ℓ := by
  have h1 := F.kA
  have h2 : 0 < Real.log (1/b) := Real.log_pos (by rw [lt_div_iff₀ F.b0]; linarith [F.b1])
  have h3 : Real.log b = -Real.log (1/b) := by rw [one_div,Real.log_inv,neg_neg]
  have h4 := mul_le_mul_of_nonneg_left F.m3 F.τ0.le
  have h5 := mul_le_mul_of_nonneg_right h4 h2.le
  have h6 : 0 ≤ τ*m*Real.log (1/b) := mul_nonneg (mul_nonneg F.τ0.le (Nat.cast_nonneg _)) h2.le
  rw [h3]
  nlinarith

theorem eight (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    ((2*A*k*T : ℕ):ℝ)*ℓ + m*(Real.log 2 - L*ℓ) ≤ -(11*n)*ℓ := by
  have hβ := F.β0
  have h1 : 12*(n:ℝ) ≤ ((L:ℝ)-1)*m := by
    have h2 := F.hL
    have h3 : 13*(n:ℝ) ≤ ((L:ℝ)-1)*(β*n) := by
      calc 13*(n:ℝ) = 13/β*(β*n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_pos hβ F.n0).le
    have h4 : 0 ≤ (L:ℝ)-1 := le_trans (by positivity) h2
    have h5 := mul_le_mul_of_nonneg_left F.m2 h4
    have := F.n8
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 F.ℓ0.le
  have h3 := mul_le_mul_of_nonneg_right F.kT F.ℓ0.le
  have h4 := mul_le_mul_of_nonneg_left F.hℓ (Nat.cast_nonneg (α := ℝ) m)
  push_cast
  nlinarith

theorem nine1 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    (n:ℝ)*Real.log (1+θ) ≤ δ*n*(κ*ℓ) := by
  have h1 : Real.log (1+θ) ≤ θ := by
    have := Real.log_le_sub_one_of_pos (by linarith [F.θ0] : 0 < 1+θ)
    linarith
  calc _ ≤ (n:ℝ)*(δ*(κ*ℓ)) := mul_le_mul_of_nonneg_left (h1.trans F.θ1) F.n0.le
    _ = _ := by ring

theorem nine2 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    ((k^2 : ℕ):ℝ)*ℓ ≤ δ*n*k*(κ*ℓ) := by
  have h1 := mul_le_mul_of_nonneg_right F.kδκ (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) F.ℓ0.le)
  push_cast
  nlinarith

theorem Jn (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : (J:ℝ)*k ≤ n := by
  have h1 := F.J1
  have h2 : (1-δ)*κ ≤ 1 := by
    have := F.δ0; have := F.κ1; have := F.κ0; have := F.δ1
    nlinarith
  have := mul_le_mul_of_nonneg_right h2 F.n0.le
  linarith

theorem Jn' (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : (J:ℝ) ≤ n :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) F.k1).trans F.Jn

theorem LJ (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) : L ≤ J := by
  have h1 := F.kL.trans_lt F.J2
  have h2 := lt_of_mul_lt_mul_right h1 (Nat.cast_nonneg k)
  have : (L:ℝ) < J := by linarith
  exact_mod_cast this.le

theorem nine3 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    8*(n:ℝ)^k*((J:ℝ)+1)^k ≤ Real.exp (δ*n*k*(κ*ℓ)) := by
  have hn := F.n0
  have h1 : (n:ℝ)^k*((J:ℝ)+1)^k ≤ (n:ℝ)^k*((n:ℝ)+1)^k := by
    have := F.Jn'
    gcongr
  have h2 : (8:ℝ) ≤ 8^k := by
    have : 1 ≤ k := by exact_mod_cast F.k1
    exact le_self_pow₀ (by norm_num) (by omega)
  calc _ = 8*((n:ℝ)^k*((J:ℝ)+1)^k) := by ring
    _ ≤ 8^k*((n:ℝ)^k*((n:ℝ)+1)^k) := mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = (8*n*(n+1))^k := by rw [mul_pow,mul_pow,mul_assoc]
    _ = Real.exp (k*Real.log (8*n*(n+1))) := by
      rw [Real.exp_natCast_mul,Real.exp_log (by positivity)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc _ ≤ (k:ℝ)*(δ*n*(κ*ℓ)) := mul_le_mul_of_nonneg_left F.n9 (Nat.cast_nonneg _)
        _ = _ := by ring

theorem nine4 (F : Facts ℓ κ δ τ β θ e₀ b L T C A n k m j J) :
    4*(n:ℝ)^k ≤ Real.exp (16*n*k*ℓ) := by
  have hn := F.n0
  have hk : 1 ≤ k := by exact_mod_cast F.k1
  have hn1 : 1 ≤ n := by exact_mod_cast hn
  have h2 : (4:ℝ) ≤ 4^k := le_self_pow₀ (by norm_num) (by omega)
  have h3 : 4*(n:ℝ) ≤ Real.exp (16*n*ℓ) := by
    have h4 : (n:ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h5 : (4:ℝ)*n ≤ 2^(16*n) := by
      calc (4:ℝ)*n ≤ 2^2*2^n := by linarith
        _ = 2^(2+n) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    refine h5.trans ?_
    rw [← Real.exp_log (by positivity : (0:ℝ) < 2^(16*n)),Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left F.hℓ (by positivity)
  calc _ ≤ 4^k*(n:ℝ)^k := by gcongr
    _ = (4*(n:ℝ))^k := (mul_pow _ _ _).symm
    _ ≤ Real.exp (16*n*ℓ)^k := pow_le_pow_left₀ (by positivity) h3 k
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

end Facts

/-- The numbers of the text satisfy these inequalities for all large `n`. -/
theorem exists_facts {ℓ κ δ τ β θ e₀ b : ℝ} {L T C A : ℕ} (hℓ : Real.log 2 ≤ ℓ) (κ0 : 0 < κ) (κ1 : κ ≤ 1)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1/8) (τ0 : 0 < τ) (τ1 : τ ≤ 1/2) (hβ : β = δ/8)
    (hθ : θ = min (δ/2) (δ*(κ*ℓ))) (he : e₀ = θ/2) (b0 : 0 < b) (b1 : b < 1)
    (hL : L = ⌈13/β⌉₊ + 1) (hT : 1 ≤ T) (hC : C = 1 + ⌈88/(κ*β)⌉₊)
    (hA : A = C + 1 + ⌈44/(κ*β) + 2*(Real.log (1/e₀)/ℓ)⌉₊) {ρ : ℝ}
    (hρ : ρ = min (δ/4) (min (δ*κ) (min (τ/2) (min ((1-δ)*κ/(L+1)) (min (τ*β/(32*L*(ℓ/Real.log 2)))
      (min (κ*β/(8*C)) (min (τ*β*Real.log (1/b)/(32*A*ℓ)) (1/(2*A*T))))))))) :
    0 < ρ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ ρ*n →
      Facts ℓ κ δ τ β θ e₀ b L T C A n k ⌊β*n⌋₊ ⌊κ*(⌊β*n⌋₊:ℕ)/2⌋₊ ⌊(1-δ)*κ*n/k⌋₊ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ℓ0 : 0 < ℓ := h2.trans_le hℓ
  have β0 : 0 < β := by rw [hβ]; positivity
  have θ0 : 0 < θ := by rw [hθ]; exact lt_min (by positivity) (by positivity)
  have hLn : 1 ≤ L := by omega
  have hCn : 1 ≤ C := by omega
  have hAn : 1 ≤ A := by omega
  have L0 : (0:ℝ) < L := by exact_mod_cast hLn
  have C0 : (0:ℝ) < C := by exact_mod_cast hCn
  have A0 : (0:ℝ) < A := by exact_mod_cast hAn
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have hb : 0 < Real.log (1/b) := Real.log_pos (by rw [lt_div_iff₀ b0]; linarith)
  have hδ' : 0 < 1-δ := by linarith
  have ρ0 : 0 < ρ := by
    rw [hρ]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  refine ⟨ρ0,?_⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have big (c d : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, d ≤ c*n := (hn.const_mul_atTop hc).eventually_ge_atTop d
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log (8*n*(n+1)) ≤ δ*n*(κ*ℓ) := by
    have h3 : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (nhds 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hn
      exact this
    have hpos : 0 < δ*(κ*ℓ)/3 := by positivity
    filter_upwards [h3.eventually_le_const hpos,big (δ*(κ*ℓ)/3) (Real.log 16) hpos,eventually_ge_atTop 1] with n h4 h5 h6
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h6
    have hn0 : (0:ℝ) < n := by linarith
    rw [div_le_iff₀ hn0] at h4
    calc Real.log (8*n*(n+1)) ≤ Real.log (16*(n*n)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log 16 + (Real.log n + Real.log n) := by
          rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hn0.ne' hn0.ne']
      _ ≤ _ := by linarith
  have hev := (((((big (κ*β) 6 (by positivity)).and (big (τ*β) 32 (by positivity))).and
    (big (7/16*δ*(κ*ℓ)) (Real.log 2) (by positivity))).and
    (big (κ*β/8*ℓ) (Real.log (2/e₀)) (by positivity))).and (eventually_ge_atTop L)).and hlog
  obtain ⟨n₀,h⟩ := eventually_atTop.mp hev
  refine ⟨n₀,fun n hnn k hk hkρ => ?_⟩
  obtain ⟨⟨⟨⟨⟨n1,n2⟩,n4⟩,n5⟩,n8⟩,n9⟩ := h n hnn
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have bound {c : ℝ} (hc : ρ ≤ c) : (k:ℝ) ≤ c*n := hkρ.trans (mul_le_mul_of_nonneg_right hc nn)
  have r1 : ρ ≤ δ/4 := by rw [hρ]; exact min_le_left _ _
  have r2 : ρ ≤ δ*κ := by rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ ≤ τ/2 := by rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : ρ ≤ (1-δ)*κ/(L+1) := by
    rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r5 : ρ ≤ τ*β/(32*L*(ℓ/Real.log 2)) := by
    rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have r6 : ρ ≤ κ*β/(8*C) := by
    rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have r7 : ρ ≤ τ*β*Real.log (1/b)/(32*A*ℓ) := by
    rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have r8 : ρ ≤ 1/(2*A*T) := by
    rw [hρ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  refine ⟨hℓ,κ0,κ1,δ0,δ1,τ0,τ1,hβ,θ0,by rw [hθ]; exact min_le_right _ _,?_,he,b0,b1,?_,?_,?_,k1,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,by linarith,by linarith,by linarith,by linarith,by exact_mod_cast n8,n9⟩
  · have : θ ≤ δ/2 := by rw [hθ]; exact min_le_left _ _
    linarith
  · rw [hL]; push_cast; have := Nat.le_ceil (13/β); linarith
  · rw [hC]; push_cast; have := Nat.le_ceil (88/(κ*β)); linarith
  · rw [hA]; push_cast; have := Nat.le_ceil (44/(κ*β) + 2*(Real.log (1/e₀)/ℓ)); linarith
  · have := bound r1; linarith
  · exact bound r2
  · have := bound r3; linarith
  · have := bound r4
    calc _ ≤ ((L:ℝ)+1)*((1-δ)*κ/(L+1)*n) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  · have := bound r5
    calc _ ≤ 32*L*(τ*β/(32*L*(ℓ/Real.log 2))*n)*ℓ := by gcongr
      _ = _ := by field_simp
  · have := bound r6
    calc _ ≤ 8*C*(κ*β/(8*C)*n) := by gcongr
      _ = _ := by field_simp
  · have := bound r7
    calc _ ≤ 32*A*(τ*β*Real.log (1/b)/(32*A*ℓ)*n)*ℓ := by gcongr
      _ = _ := by field_simp
  · have := bound r8
    calc _ ≤ 2*(A:ℝ)*T*(1/(2*A*T)*n) := by gcongr
      _ = _ := by field_simp
  · exact Nat.floor_le (by positivity)
  · exact (Nat.sub_one_lt_floor (β*n)).le
  · exact Nat.floor_le (by positivity)
  · exact (Nat.sub_one_lt_floor _).le
  · have := Nat.floor_le (by positivity : 0 ≤ (1-δ)*κ*n/k)
    rwa [le_div_iff₀ k0] at this
  · have := Nat.lt_floor_add_one ((1-δ)*κ*n/k)
    rwa [div_lt_iff₀ k0] at this

end JSS.Constants
