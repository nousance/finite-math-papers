module

public import Review.BallsBalanceProof.Limit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Signed sums of letters by Fourier inversion. -/

noncomputable section
namespace BallsBalance
open Finset MeasureTheory Matrix
open scoped Real Classical ComplexConjugate

variable {r : ℕ} {L : Finset (Fin r → ℕ)} {ι : Type} [Fintype ι]

/-- The assignments with the signed sum v. -/
def hits (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) : Finset (ι → Fin r → ℕ) :=
  {x ∈ Fintype.piFinset fun _ => L | ∀ a, ∑ i, σ i * (x i a : ℤ) = v a}

def prob (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) : ℝ := #(hits L σ v) / (#L : ℝ) ^ Fintype.card ι

theorem line_integral (k : ℤ) : ∫ x in Set.Icc (-π) π, Complex.exp (x * k * Complex.I) = if k = 0 then 2 * π else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h; simp; ring
  · have c : (k * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have := integral_exp_mul_complex (a := -π) (b := π) c
    have e : ∀ x : ℝ, Complex.exp (x * k * Complex.I) = Complex.exp (k * Complex.I * x) := fun x => by
      congr 1; ring
    simp_rw [e]
    rw [this]
    have p : Complex.exp (k * Complex.I * (π : ℝ)) = Complex.exp (k * Complex.I * ((-π : ℝ) : ℂ)) := by
      have := Complex.exp_periodic.int_mul k (k * Complex.I * ((-π : ℝ) : ℂ))
      rw [← this]; congr 1; push_cast; ring
    rw [p, sub_self, zero_div]; simp

theorem cube_integral (k : Fin r → ℤ) :
    ∫ θ in cube r, Complex.exp ((∑ a, θ a * k a : ℝ) * Complex.I) = if k = 0 then ((2 * π) ^ r : ℂ) else 0 := by
  have e : ∀ θ : Fin r → ℝ, Complex.exp ((∑ a, θ a * k a : ℝ) * Complex.I) =
      ∏ a, Complex.exp (θ a * k a * Complex.I) := by
    intro θ; rw [← Complex.exp_sum]; congr 1; push_cast; rw [sum_mul]
  simp_rw [e]
  have c : cube r = Set.univ.pi fun _ => Set.Icc (-π) π := by
    unfold cube; rw [← Set.pi_univ_Icc]
  rw [c, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun a (x : ℝ) => Complex.exp (x * k a * Complex.I))]
  simp_rw [line_integral]
  split_ifs with h
  · subst h; simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ a) ?_
    have : ¬ k a = 0 := ha
    simp [this]

theorem phi_neg (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) : phi L (-θ) = conj (phi L θ) := by
  unfold phi
  rw [map_div₀, map_sum, map_natCast]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  simp [dotp]

/-- The transform of a signed sum. -/
def trans (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) (θ : Fin r → ℝ) : ℂ :=
  (∏ i, phi L ((σ i : ℝ) • θ)) * Complex.exp ((∑ a, θ a * (-v a : ℤ) : ℝ) * Complex.I)

@[fun_prop] theorem trans_cont (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) : Continuous (trans L σ v) := by
  have : ∀ i, Continuous fun θ : Fin r → ℝ => phi L ((σ i : ℝ) • θ) := fun i => (phi_cont L).comp (by fun_prop)
  unfold trans; fun_prop

theorem inversion (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) :
    ∫ θ in cube r, trans L σ v θ = ((2 * π) ^ r * prob L σ v : ℝ) := by
  have e : ∀ θ : Fin r → ℝ, trans L σ v θ = (∑ x ∈ Fintype.piFinset fun _ : ι => L,
      Complex.exp ((∑ a, θ a * ((∑ i, σ i * (x i a : ℤ) - v a : ℤ) : ℝ) : ℝ) * Complex.I)) / (#L : ℂ) ^ Fintype.card ι := by
    intro θ
    unfold trans phi
    rw [prod_div_distrib, prod_const, card_univ, div_mul_eq_mul_div, prod_univ_sum, sum_mul]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [← sum_mul, ← add_mul]
    congr 1
    norm_cast
    unfold dotp
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    push_cast
    rw [mul_sub, mul_sum, mul_neg, ← sub_eq_add_neg]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]; ring
  simp_rw [e]
  rw [integral_div, integral_finsetSum _ fun x _ => ?_]
  · simp_rw [cube_integral]
    unfold prob hits
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (Fintype.piFinset fun _ : ι => L).filter (fun x => (fun a => ∑ i, σ i * (x i a : ℤ) - v a) = 0) =
        (Fintype.piFinset fun _ : ι => L).filter (fun x => ∀ a, ∑ i, σ i * (x i a : ℤ) = v a) := by
      apply filter_congr; intro x _; rw [funext_iff]; simp only [Pi.zero_apply, sub_eq_zero]
    rw [this]; push_cast; ring
  · exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact cube_compact

theorem norm_pow_sub {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) : ‖1 - u ^ k‖ ≤ k * ‖1 - u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 1 - u ^ (k + 1) = (1 - u ^ k) + u ^ k * (1 - u) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]; push_cast; linarith

theorem exp_near (t : ℝ) : ‖1 - Complex.exp (t * Complex.I)‖ ≤ |t| := by
  rw [norm_sub_rev, mul_comm]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)

theorem Good.one_sub (h : Good L) (θ : Fin r → ℝ) : ‖1 - phi L θ‖ ≤ √(size L * nrm θ) := by
  have m0 := h.card_pos
  have e : 1 - phi L θ = (∑ x ∈ L, (1 - Complex.exp (dotp θ x * Complex.I))) / #L := by
    unfold phi
    have : (#L : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, div_self this]
  rw [e, norm_div, Complex.norm_natCast, div_le_iff₀ m0]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x hx => (exp_near _).trans ?_).trans (by
    rw [nsmul_eq_mul, mul_comm]))
  exact Real.abs_le_sqrt (dotp_sq hx θ)

/-- The direction of the characteristic function. -/
theorem Good.unit_near (h : Good L) (θ : Fin r → ℝ) (nz : phi L θ ≠ 0) :
    ‖1 - phi L θ / ‖phi L θ‖‖ ^ 2 ≤ 16 * size L * nrm θ := by
  have n0 : 0 < ‖phi L θ‖ := norm_pos_iff.mpr nz
  have s0 : 0 ≤ size L * nrm θ := mul_nonneg (size_nonneg L) (nrm_nonneg θ)
  have u1 : ‖phi L θ / ‖phi L θ‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self n0.ne']
  have h1 := h.one_sub θ
  by_cases c : size L * nrm θ ≤ 1 / 4
  · have h2 : ‖1 - phi L θ‖ ≤ 1 / 2 := by
      refine h1.trans ?_
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h3 : 1 - ‖phi L θ‖ ≤ ‖1 - phi L θ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (phi L θ); rwa [norm_one] at this
    have e : 1 - phi L θ / ‖phi L θ‖ = ((‖phi L θ‖ - 1 : ℝ) + (1 - phi L θ)) / ‖phi L θ‖ := by
      have : (‖phi L θ‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
      field_simp; push_cast; ring
    have h4 : ‖1 - phi L θ / ‖phi L θ‖‖ ≤ 4 * √(size L * nrm θ) := by
      rw [e, norm_div, Complex.norm_real, norm_norm, div_le_iff₀ n0]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [phi_le_one L θ])]
      nlinarith [Real.sqrt_nonneg (size L * nrm θ)]
    calc _ ≤ (4 * √(size L * nrm θ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt s0]; ring
  · have : ‖1 - phi L θ / ‖phi L θ‖‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_; rw [u1, norm_one]; norm_num
    nlinarith [norm_nonneg (1 - phi L θ / ‖phi L θ‖)]

theorem re_near {w : ℂ} (hw : ‖w‖ = 1) : 1 - w.re = ‖1 - w‖ ^ 2 / 2 := by
  have h1 : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; linarith
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; linarith

/-- The real part of the transform is close to the modulus. -/
theorem Good.trans_near (h : Good L) (σ : ι → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (v : Fin r → ℤ) (θ : Fin r → ℝ) :
    |(trans L σ v θ).re - ‖phi L θ‖ ^ Fintype.card ι| ≤
      (16 * size L * (∑ i, σ i : ℤ) ^ 2 + ∑ a, (v a : ℝ) ^ 2) * (‖phi L θ‖ ^ Fintype.card ι * nrm θ) := by
  set P : Finset ι := {i | σ i = 1}
  set M : Finset ι := {i | ¬ σ i = 1}
  have cardι : #P + #M = Fintype.card ι := card_filter_add_card_filter_not _
  have sumσ : ∑ i, σ i = (#P : ℤ) - #M := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => σ i = 1),
      sum_congr rfl (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ P, σ i = 1),
      sum_congr rfl (fun i hi => (hσ i).resolve_left (mem_filter.mp hi).2 : ∀ i ∈ M, σ i = -1)]
    simp [P, M]; ring
  have prodσ : ∏ i, phi L ((σ i : ℝ) • θ) = phi L θ ^ #P * conj (phi L θ) ^ #M := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i => σ i = 1)]
    congr 1
    · rw [← prod_const]; exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; simp
    · rw [← prod_const]; exact prod_congr rfl fun i hi => by
        rw [(hσ i).resolve_left (mem_filter.mp hi).2, ← phi_neg]; simp
  set w' := Complex.exp ((∑ a, θ a * (-v a : ℤ) : ℝ) * Complex.I) with hw'
  have nw' : ‖w'‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have dw' : ‖1 - w'‖ ^ 2 ≤ (∑ a, (v a : ℝ) ^ 2) * nrm θ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (exp_near _) 2).trans ?_
    rw [sq_abs, mul_comm]
    have := sum_mul_sq_le_sq_mul_sq univ θ (fun a => ((-v a : ℤ) : ℝ))
    refine this.trans (le_of_eq ?_)
    unfold nrm; congr 1; exact sum_congr rfl fun a _ => by push_cast; ring
  have s0 := size_nonneg L
  have n0 := nrm_nonneg θ
  rw [← cardι]
  by_cases nz : phi L θ = 0
  · unfold trans
    rw [prodσ, nz]
    by_cases z : #P = 0 ∧ #M = 0
    · rw [z.1, z.2]
      simp only [map_zero, pow_zero, one_mul, add_zero, mul_one]
      rw [abs_sub_comm, re_near nw', abs_of_nonneg (by positivity)]
      have : 0 ≤ 16 * size L * ((∑ i, σ i : ℤ) : ℝ) ^ 2 * nrm θ := by positivity
      nlinarith [sq_nonneg ‖1 - w'‖]
    · have e1 : (0 : ℂ) ^ #P * (conj (0 : ℂ)) ^ #M = 0 := by
        rw [map_zero, ← pow_add, zero_pow (by omega)]
      have e2 : ‖(0 : ℂ)‖ ^ (#P + #M) = 0 := by rw [norm_zero, zero_pow (by omega)]
      rw [e1, e2]; simp
  have m0 : 0 < ‖phi L θ‖ := norm_pos_iff.mpr nz
  set u := phi L θ / ‖phi L θ‖ with hu
  have u1 : ‖u‖ = 1 := by rw [hu, norm_div, Complex.norm_real, norm_norm, div_self m0.ne']
  have du := h.unit_near θ nz
  rw [← hu] at du
  have pu : phi L θ = ‖phi L θ‖ * u := by
    rw [hu, mul_div_cancel₀]; exact_mod_cast m0.ne'
  have uu : u * conj u = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u1]; simp
  have cu : ‖1 - conj u‖ = ‖1 - u‖ := by
    rw [← Complex.norm_conj (1 - u), map_sub, map_one]
  have dW : ‖1 - u ^ #P * conj u ^ #M‖ ^ 2 ≤ ((∑ i, σ i : ℤ) : ℝ) ^ 2 * ‖1 - u‖ ^ 2 := by
    rw [← mul_pow, sumσ]
    rw [← sq_abs (((((#P : ℤ) - #M : ℤ)) : ℝ) * ‖1 - u‖), abs_mul, abs_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rcases le_total #M #P with le | le
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
      have e : u ^ #P * conj u ^ #M = u ^ k := by
        rw [hk, pow_add, mul_right_comm, ← mul_pow, uu, one_pow, one_mul]
      rw [e, hk]
      have : |((((#M + k : ℕ) : ℤ) - #M : ℤ) : ℝ)| = k := by push_cast; rw [add_sub_cancel_left]; simp
      rw [this]; exact norm_pow_sub u1 k
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
      have e : u ^ #P * conj u ^ #M = conj u ^ k := by
        rw [hk, pow_add, ← mul_assoc, ← mul_pow, uu, one_pow, one_mul]
      rw [e, hk, ← cu]
      have : |(((#P : ℤ) - ((#P + k : ℕ) : ℤ) : ℤ) : ℝ)| = k := by
        push_cast; rw [show (#P : ℝ) - (#P + k) = -k by ring, abs_neg]; simp
      rw [this]; exact norm_pow_sub (by rw [Complex.norm_conj, u1]) k
  set W := u ^ #P * conj u ^ #M * w' with hW
  have W1 : ‖W‖ = 1 := by
    rw [hW, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, u1, nw']; simp
  have tr : trans L σ v θ = (‖phi L θ‖ ^ (#P + #M) : ℝ) * W := by
    unfold trans; rw [prodσ, hW, ← hw']
    conv_lhs => rw [pu]
    rw [map_mul, Complex.conj_ofReal, mul_pow, mul_pow, Complex.ofReal_pow, pow_add]; ring
  have dis : ‖1 - W‖ ^ 2 ≤ 2 * ‖1 - u ^ #P * conj u ^ #M‖ ^ 2 + 2 * ‖1 - w'‖ ^ 2 := by
    have e : 1 - W = (1 - u ^ #P * conj u ^ #M) + u ^ #P * conj u ^ #M * (1 - w') := by rw [hW]; ring
    have le : ‖1 - W‖ ≤ ‖1 - u ^ #P * conj u ^ #M‖ + ‖1 - w'‖ := by
      rw [e]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul (u ^ #P * conj u ^ #M), norm_mul, norm_pow, norm_pow, Complex.norm_conj, u1]; simp
    have := pow_le_pow_left₀ (norm_nonneg _) le 2
    nlinarith [sq_nonneg (‖1 - u ^ #P * conj u ^ #M‖ - ‖1 - w'‖)]
  rw [tr, Complex.re_ofReal_mul]
  have e : ‖phi L θ‖ ^ (#P + #M) * W.re - ‖phi L θ‖ ^ (#P + #M) = -(‖phi L θ‖ ^ (#P + #M) * (1 - W.re)) := by ring
  rw [e, abs_neg, re_near W1, abs_of_nonneg (by positivity)]
  have fin : ‖1 - W‖ ^ 2 / 2 ≤ (16 * size L * ((∑ i, σ i : ℤ) : ℝ) ^ 2 + ∑ a, (v a : ℝ) ^ 2) * nrm θ := by
    have := mul_le_mul_of_nonneg_left du (sq_nonneg ((∑ i, σ i : ℤ) : ℝ))
    nlinarith
  calc _ ≤ ‖phi L θ‖ ^ (#P + #M) * _ := mul_le_mul_of_nonneg_left fin (by positivity)
    _ = _ := by ring

theorem prob_re (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) :
    prob L σ v = ((2 * π) ^ r)⁻¹ * ∫ θ in cube r, (trans L σ v θ).re := by
  have i : IntegrableOn (trans L σ v) (cube r) :=
    (trans_cont L σ v).continuousOn.integrableOn_compact cube_compact
  have h := congrArg Complex.re (inversion L σ v)
  have e : ∫ θ in cube r, (trans L σ v θ).re = (∫ θ in cube r, trans L σ v θ).re := by
    have := integral_re i.integrable
    simpa using this
  rw [e, h, Complex.ofReal_re, inv_mul_cancel_left₀ (by positivity)]

/-- With balanced signs and all letters the probability of zero sum is the integral. -/
theorem Good.balanced (h : Good L) (σ : ι → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (z : ∑ i, σ i = 0) :
    prob L σ 0 = In L (Fintype.card ι) := by
  rw [prob_re, In]
  congr 1
  refine setIntegral_congr_fun cube_meas fun θ _ => ?_
  have := h.trans_near σ hσ 0 θ
  rw [z] at this
  simp only [Int.cast_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sum_const_zero, add_zero, zero_mul] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- Lemma 3.2, second part. -/
theorem Good.balance (h : Good L) : ∃ C, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ), 1 ≤ n →
    Fintype.card ι ≤ n → n ≤ 2 * Fintype.card ι → ∀ (σ : ι → ℤ), (∀ i, σ i = 1 ∨ σ i = -1) → ∀ v : Fin r → ℤ,
    |prob L σ v / In L n - 1| ≤
      C * (((n : ℝ) - Fintype.card ι) + ((∑ i, σ i : ℤ) : ℝ) ^ 2 + ∑ a, (v a : ℝ) ^ 2) / n := by
  obtain ⟨C, C0, mom⟩ := h.moment
  obtain ⟨c, c0, low⟩ := h.lower
  have s0 := size_nonneg L
  set K := 16 * size L + 1 with hK
  have K0 : 0 < K := by positivity
  refine ⟨C * K * 2 * √2 ^ r / c, by positivity, fun ι _ n hn le le2 σ hσ v => ?_⟩
  set N := Fintype.card ι
  have N1 : 1 ≤ N := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have N0 : (0 : ℝ) < N := by exact_mod_cast N1
  have leR : (N : ℝ) ≤ n := by exact_mod_cast le
  have le2R : (n : ℝ) ≤ 2 * N := by exact_mod_cast le2
  set s : ℝ := ((n : ℝ) - N) + ((∑ i, σ i : ℤ) : ℝ) ^ 2 + ∑ a, (v a : ℝ) ^ 2 with hs
  have v0 : 0 ≤ ∑ a, (v a : ℝ) ^ 2 := by positivity
  have s0' : 0 ≤ s := by have := sq_nonneg ((∑ i, σ i : ℤ) : ℝ); linarith
  have I0 : 0 < In L n := lt_of_lt_of_le (by positivity) (low n hn)
  have key := mom N N1 (fun θ => (trans L σ v θ).re - ‖phi L θ‖ ^ n) (K * s) (by positivity) (by
    intro θ _
    have h1 := h.trans_near σ hσ v θ
    have h2 : |‖phi L θ‖ ^ N - ‖phi L θ‖ ^ n| ≤ 2 * size L * (n - N) * (‖phi L θ‖ ^ N * nrm θ) := by
      have p1 := phi_le_one L θ
      have b := one_add_mul_le_pow (a := ‖phi L θ‖ - 1) (by linarith [norm_nonneg (phi L θ)]) (n - N)
      rw [show 1 + (‖phi L θ‖ - 1) = ‖phi L θ‖ by ring, Nat.cast_sub le] at b
      have e : ‖phi L θ‖ ^ N - ‖phi L θ‖ ^ n = ‖phi L θ‖ ^ N * (1 - ‖phi L θ‖ ^ (n - N)) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' le]
      have p2 : 1 - ‖phi L θ‖ ≤ 2 * size L * nrm θ := by
        linarith [one_sub_phi L θ, h.phi_lower θ, h.q_upper θ]
      have p3 : 1 - ‖phi L θ‖ ^ (n - N) ≤ (n - N) * (2 * size L * nrm θ) := by
        have := mul_le_mul_of_nonneg_left p2 (sub_nonneg.mpr leR)
        linarith
      rw [e, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) p1)))]
      calc _ ≤ ‖phi L θ‖ ^ N * ((n - N) * (2 * size L * nrm θ)) := mul_le_mul_of_nonneg_left p3 (by positivity)
        _ = _ := by ring
    have h3 := abs_sub_le (trans L σ v θ).re (‖phi L θ‖ ^ N) (‖phi L θ‖ ^ n)
    refine h3.trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (nrm_nonneg _))
    rw [hK, hs]
    have a1 := sub_nonneg.mpr leR
    have a2 := sq_nonneg ((∑ i, σ i : ℤ) : ℝ)
    nlinarith [mul_nonneg s0 a1, mul_nonneg s0 v0])
  have ire : IntegrableOn (fun θ => (trans L σ v θ).re) (cube r) :=
    (Complex.continuous_re.comp (trans_cont L σ v)).continuousOn.integrableOn_compact cube_compact
  have iphi : IntegrableOn (fun θ => ‖phi L θ‖ ^ n) (cube r) :=
    (by fun_prop : Continuous fun θ => ‖phi L θ‖ ^ n).continuousOn.integrableOn_compact cube_compact
  have e : prob L σ v - In L n = ((2 * π) ^ r)⁻¹ * ∫ θ in cube r, ((trans L σ v θ).re - ‖phi L θ‖ ^ n) := by
    rw [integral_sub ire iphi, prob_re, In]; ring
  have k1 : |prob L σ v - In L n| ≤ C * (K * s) / N * ((√(N : ℝ))⁻¹) ^ r := by
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ((2 * π) ^ r)⁻¹)]; exact key
  have k2 : (√(N : ℝ))⁻¹ ≤ √2 * (√(n : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have k3 : C * (K * s) / N ≤ C * (K * s) * 2 / n := by
    rw [div_le_div_iff₀ N0 n0]
    have : 0 ≤ C * (K * s) := by positivity
    nlinarith
  have k4 : |prob L σ v - In L n| ≤ C * (K * s) * 2 / n * (√2 * (√(n : ℝ))⁻¹) ^ r := k1.trans (by gcongr)
  rw [div_sub_one I0.ne', abs_div, abs_of_pos I0, div_le_iff₀ I0]
  calc _ ≤ _ := k4
    _ = C * K * 2 * √2 ^ r / c * s / n * (c * (√(n : ℝ))⁻¹ ^ r) := by rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (low n hn) (by positivity)

end BallsBalance
