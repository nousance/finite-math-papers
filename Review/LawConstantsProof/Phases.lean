module

public import Review.LawConstantsProof.Setup
public import Review.LawEveryProof.Subgroups
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Padics.RingHoms

/-! Lemma 19.2 with the function `U₀` of the text. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Constants

open Finset Real
open scoped Classical ComplexConjugate

/-! ## The distance to the nearest integer -/

section Nearest
variable {N : ℕ} [NeZero N]

def nearest (a : ZMod N) : ℝ := |(a.val:ℝ)/N - round ((a.val:ℝ)/N)|

theorem N0 : (0:ℝ) < N := by exact_mod_cast NeZero.pos N

theorem nearest_le {a : ZMod N} {s : ℝ} {m : ℤ} (h : (a.val:ℝ)/N = s + m) (k : ℤ) : nearest a ≤ |s - k| := by
  unfold nearest
  refine (round_le _ (k + m)).trans (le_of_eq ?_)
  rw [h]
  congr 1
  push_cast
  ring

theorem shift_int {a : ZMod N} {t : ℤ} (h : ((t : ℤ) : ZMod N) = a) : ∃ m : ℤ, (a.val:ℝ)/N = (t:ℝ)/N + m := by
  have h1 : (((a.val : ℤ)) : ZMod N) = ((t : ℤ) : ZMod N) := by
    rw [h]; simp
  obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub t a.val N).mp h1.symm
  refine ⟨m,?_⟩
  have h2 : ((a.val:ℤ):ℝ) = t + N*m := by
    have : ((a.val:ℤ)) = t + N*m := by linarith
    exact_mod_cast congrArg (fun z : ℤ => (z:ℝ)) this
  have hN : (N:ℝ) ≠ 0 := N0.ne'
  rw [show (a.val:ℝ) = ((a.val:ℤ):ℝ) by simp,h2]
  field_simp

theorem nearest_nonneg (a : ZMod N) : 0 ≤ nearest a := abs_nonneg _
theorem nearest_half (a : ZMod N) : nearest a ≤ 1/2 := abs_sub_round _

theorem nearest_sub (a b : ZMod N) : nearest (a - b) ≤ nearest a + nearest b := by
  obtain ⟨m,hm⟩ := shift_int (a := a - b) (t := (a.val:ℤ) - b.val) (by simp)
  push_cast at hm
  refine (nearest_le hm (round ((a.val:ℝ)/N) - round ((b.val:ℝ)/N))).trans ?_
  unfold nearest
  refine le_trans (le_of_eq ?_) (abs_sub _ _)
  congr 1
  push_cast
  ring

theorem nearest_mul (c : ℕ) (a : ZMod N) : nearest ((c:ZMod N)*a) ≤ c*nearest a := by
  obtain ⟨m,hm⟩ := shift_int (a := (c:ZMod N)*a) (t := (c:ℤ)*a.val) (by simp)
  push_cast at hm
  refine (nearest_le hm (c*round ((a.val:ℝ)/N))).trans (le_of_eq ?_)
  unfold nearest
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c),← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)]
  congr 1
  push_cast
  ring

/-- An element killed by `M` is a multiple of `1/M` modulo one. -/
theorem killed {M : ℕ} (hM : 0 < M) {a : ZMod N} (ha : a ≠ 0) (h : (M:ZMod N)*a = 0) :
    1/(M:ℝ) ≤ (a.val:ℝ)/N ∧ (a.val:ℝ)/N ≤ 1 - 1/M := by
  have h1 : N ∣ M*a.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val,h]
  obtain ⟨m,hm⟩ := h1
  have hv : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
  have hN := NeZero.pos N
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h,mul_zero] at hm
      exact absurd hm (Nat.mul_pos hM hv).ne'
    · exact h
  have hm1 : m < M := by
    have h2 : N*m < N*M := by
      rw [← hm,Nat.mul_comm N M]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hM
    exact Nat.lt_of_mul_lt_mul_left h2
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have e : (a.val:ℝ)/N = m/M := by
    rw [div_eq_div_iff N0.ne' hMR.ne']
    have : (M:ℝ)*a.val = N*m := by exact_mod_cast hm
    linarith
  rw [e]
  have h3 : (1:ℝ) ≤ m := by exact_mod_cast hm0
  have h4 : (m:ℝ) + 1 ≤ M := by exact_mod_cast hm1
  constructor
  · exact div_le_div_of_nonneg_right h3 hMR.le
  · rw [le_sub_iff_add_le,← add_div,div_le_one hMR]
    exact h4

theorem killed_nearest {M : ℕ} (hM : 0 < M) {a : ZMod N} (ha : a ≠ 0) (h : (M:ZMod N)*a = 0) :
    1/(M:ℝ) ≤ nearest a := by
  obtain ⟨h1,h2⟩ := killed hM ha h
  unfold nearest
  set s := (a.val:ℝ)/N
  have h0 : 0 < 1/(M:ℝ) := by positivity
  rcases le_or_gt (round s) 0 with hr | hr
  · have : (round s : ℝ) ≤ 0 := by exact_mod_cast hr
    exact le_trans (by linarith) (le_abs_self _)
  · have : (1:ℝ) ≤ round s := by exact_mod_cast hr
    refine le_trans ?_ (neg_le_abs _)
    linarith

theorem cos_nearest (a : ZMod N) : 8*nearest a^2 ≤ 1 - cos (2*π*((a.val:ℝ)/N)) := by
  set s := (a.val:ℝ)/N
  set r := s - round s
  have h1 : cos (2*π*s) = cos (2*(π*r)) := by
    have : 2*π*s = 2*(π*r) + (round s)*(2*π) := by simp only [r]; ring
    rw [this,cos_add_int_mul_two_pi]
  have hr : nearest a = |r| := rfl
  have h2 : |r| ≤ 1/2 := abs_sub_round _
  have h3 : 2*|r| ≤ |sin (π*r)| := by
    have e : |sin (π*r)| = sin (π*|r|) := by
      rw [abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_mul,abs_of_pos pi_pos]; nlinarith [pi_pos]),abs_mul,
        abs_of_pos pi_pos]
    rw [e]
    have := mul_le_sin (x := π*|r|) (by positivity) (by nlinarith [pi_pos])
    calc 2*|r| = 2/π*(π*|r|) := by field_simp
      _ ≤ _ := this
  have h4 : (2*|r|)^2 ≤ sin (π*r)^2 := by
    rw [← sq_abs (sin _)]
    exact pow_le_pow_left₀ (by positivity) h3 2
  rw [h1,cos_two_mul,cos_sq',hr]
  nlinarith

/-- The cosine away from the integers. -/
theorem cos_far {s h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ s) (h2 : s ≤ 1 - h) : cos (2*π*s) ≤ cos (2*π*h) := by
  have hπ := pi_pos
  rcases le_total s (1/2) with hs | hs
  · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · have e : cos (2*π*s) = cos (2*π*(1-s)) := by
      rw [show 2*π*(1-s) = 2*π - 2*π*s by ring,cos_two_pi_sub]
    rw [e]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

end Nearest

/-! ## Character sums -/

section Mean
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {x₁ x₂ : ι}

/-- The square of a mean of numbers of modulus one, by two of them. -/
theorem mean_square (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) (c : ι → ℂ) (hc : ∀ x, ‖c x‖ = 1) :
    ‖∑ x, (w x:ℂ)*c x‖^2 ≤ 1 - 2*w x₁*w x₂*(1 - (c x₁*conj (c x₂)).re) := by
  have h1 : ‖∑ x, (w x:ℂ)*c x‖^2 = ∑ x, ∑ y, w x*w y*(c x*conj (c y)).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have h := Complex.mul_conj (∑ x, (w x:ℂ)*c x)
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re] at h'
    rw [← h',map_sum,sum_mul_sum,Complex.re_sum]
    apply sum_congr rfl; intro x _
    rw [Complex.re_sum]
    apply sum_congr rfl; intro y _
    rw [map_mul,Complex.conj_ofReal,show (w x:ℂ)*c x*((w y:ℂ)*conj (c y)) = ((w x*w y:ℝ):ℂ)*(c x*conj (c y)) by
      push_cast; ring,Complex.re_ofReal_mul]
  have h2 (x y : ι) : 0 ≤ w x*w y*(1 - (c x*conj (c y)).re) := by
    apply mul_nonneg (mul_pos (hw x) (hw y)).le
    have := Complex.re_le_norm (c x*conj (c y))
    rw [norm_mul,Complex.norm_conj,hc,hc,mul_one] at this
    linarith
  have h3 : ∑ x, ∑ y, w x*w y*(1 - (c x*conj (c y)).re) = 1 - ‖∑ x, (w x:ℂ)*c x‖^2 := by
    rw [h1]
    simp_rw [mul_sub,mul_one,sum_sub_distrib]
    rw [← sum_mul_sum,hs,one_mul]
  have h4 : (c x₂*conj (c x₁)).re = (c x₁*conj (c x₂)).re := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  have h5 : w x₁*w x₂*(1 - (c x₁*conj (c x₂)).re) + w x₂*w x₁*(1 - (c x₂*conj (c x₁)).re) ≤
      ∑ x, ∑ y, w x*w y*(1 - (c x*conj (c y)).re) := by
    rw [← sum_product']
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
      (s := {(x₁,x₂),(x₂,x₁)}) (subset_univ _) fun p _ _ => h2 p.1 p.2)
    rw [sum_pair (fun h => hx (Prod.ext_iff.mp h).1)]
  rw [h3,h4] at h5
  linarith

end Mean

section Phi
variable {ι : Type} [Fintype ι] {w : ι → ℝ} {x₁ x₂ : ι} {q : ℕ} [Fact q.Prime] {x : ι → ℤ_[q]} {J L : ℕ}

def eJ (z : ZMod (q^J)) : ℂ := Complex.exp (2*π*Complex.I*(z.val/(q:ℂ)^J))

theorem eJ_eq (z : ZMod (q^J)) : eJ z = ZMod.stdAddChar z := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  unfold eJ
  congr 1
  push_cast
  ring

theorem norm_eJ (z : ZMod (q^J)) : ‖eJ z‖ = 1 := by rw [eJ_eq]; exact AddChar.norm_apply _ _

theorem eJ_re (z : ZMod (q^J)) : (eJ z).re = cos (2*π*((z.val:ℝ)/((q^J:ℕ):ℝ))) := by
  unfold eJ
  rw [show 2*π*Complex.I*(z.val/(q:ℂ)^J) = ((2*π*((z.val:ℝ)/((q^J:ℕ):ℝ)):ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

theorem eJ_conj (y z : ZMod (q^J)) : eJ y*conj (eJ z) = eJ (y-z) := by
  rw [eJ_eq,eJ_eq,eJ_eq,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,sub_eq_add_neg]

def phi (w : ι → ℝ) (x : ι → ℤ_[q]) (J : ℕ) (z : ZMod (q^J)) : ℂ :=
  ∑ i, (w i:ℂ)*eJ (PadicInt.toZModPow J (x i)*z)

def diff (x : ι → ℤ_[q]) (x₁ x₂ : ι) (J : ℕ) : ZMod (q^J) := PadicInt.toZModPow J (x x₁ - x x₂)

def cap₀ (σ' : ℝ) (x : ι → ℤ_[q]) (x₁ x₂ : ι) (J : ℕ) (z : ZMod (q^J)) : ℝ :=
  1 - σ'*nearest (diff x x₁ x₂ J*z)^2

theorem diff_unit (hx : PadicInt.toZMod (x x₁) ≠ PadicInt.toZMod (x x₂)) : IsUnit (diff x x₁ x₂ J) := by
  apply IsUnit.map
  by_contra h
  apply hx
  rw [← sub_eq_zero,← map_sub]
  have h1 : x x₁ - x x₂ ∈ IsLocalRing.maximalIdeal ℤ_[q] := (IsLocalRing.mem_maximalIdeal _).mpr h
  rw [← PadicInt.ker_toZMod] at h1
  exact h1

theorem phi_square (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) (z : ZMod (q^J)) :
    ‖phi w x J z‖^2 ≤ 1 - 2*w x₁*w x₂*(1 - cos (2*π*(((diff x x₁ x₂ J*z).val:ℝ)/((q^J:ℕ):ℝ)))) := by
  refine (mean_square hw hs hx _ fun i => norm_eJ _).trans (le_of_eq ?_)
  rw [eJ_conj,eJ_re,← sub_mul]
  unfold diff
  rw [map_sub]

theorem q_pos : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos

theorem claim_one (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) (z : ZMod (q^J)) :
    ‖phi w x J z‖^2 ≤ cap₀ (8*(2*w x₁*w x₂)/(q:ℝ)^2) x x₁ x₂ J ((q:ZMod (q^J))*z) := by
  refine (phi_square hw hs hx z).trans ?_
  have hσ := (sigma_range hw hs hx).1
  have h1 := cos_nearest (diff x x₁ x₂ J*z)
  have h2 := nearest_mul q (diff x x₁ x₂ J*z)
  have hq := q_pos (q := q)
  have h3 := pow_le_pow_left₀ (nearest_nonneg _) h2 2
  unfold cap₀
  rw [show diff x x₁ x₂ J*((q:ZMod (q^J))*z) = (q:ZMod (q^J))*(diff x x₁ x₂ J*z) by ring]
  have h4 : 8*(2*w x₁*w x₂)/(q:ℝ)^2*nearest ((q:ZMod (q^J))*(diff x x₁ x₂ J*z))^2 ≤
      2*w x₁*w x₂*(8*nearest (diff x x₁ x₂ J*z)^2) := by
    calc _ ≤ 8*(2*w x₁*w x₂)/(q:ℝ)^2*((q:ℝ)*nearest (diff x x₁ x₂ J*z))^2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h1 hσ.le
  linarith

theorem cap_range (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂) (z : ZMod (q^J)) :
    0 < cap₀ (8*(2*w x₁*w x₂)/(q:ℝ)^2) x x₁ x₂ J z ∧ cap₀ (8*(2*w x₁*w x₂)/(q:ℝ)^2) x x₁ x₂ J z ≤ 1 := by
  obtain ⟨h1,h2,_⟩ := sigma_range hw hs hx
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have h3 := pow_le_pow_left₀ (nearest_nonneg _) (nearest_half (diff x x₁ x₂ J*z)) 2
  have h4 : 8*(2*w x₁*w x₂)/(q:ℝ)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h5 : 0 < 8*(2*w x₁*w x₂)/(q:ℝ)^2 := by positivity
  unfold cap₀
  constructor
  · nlinarith [mul_le_mul h4 h3 (sq_nonneg _) zero_le_one]
  · have := sq_nonneg (nearest (diff x x₁ x₂ J*z))
    nlinarith

theorem claim_two (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂)
    (hr : PadicInt.toZMod (x x₁) ≠ PadicInt.toZMod (x x₂)) {z : ZMod (q^J)} (hz : z ≠ 0)
    (hL : (q:ZMod (q^J))^L*z = 0) :
    ‖phi w x J z‖ ≤ (1 - 2*w x₁*w x₂*(1 - cos (2*π/(q:ℝ)^L)))^(1/2:ℝ) := by
  have hσ := (sigma_range hw hs hx).1
  have h1 : diff x x₁ x₂ J*z ≠ 0 := by rwa [Ne,(diff_unit hr).mul_right_eq_zero]
  have h2 : ((q^L:ℕ):ZMod (q^J))*(diff x x₁ x₂ J*z) = 0 := by
    push_cast
    rw [mul_left_comm,hL,mul_zero]
  obtain ⟨h3,h4⟩ := killed (pow_pos (Fact.out : q.Prime).pos L) h1 h2
  have h5 := cos_far (by positivity) h3 h4
  have h6 : ‖phi w x J z‖^2 ≤ 1 - 2*w x₁*w x₂*(1 - cos (2*π/(q:ℝ)^L)) := by
    refine (phi_square hw hs hx z).trans ?_
    have e : 2*π*(1/((q^L:ℕ):ℝ)) = 2*π/(q:ℝ)^L := by push_cast; ring
    rw [e] at h5
    have := mul_le_mul_of_nonneg_left h5 hσ.le
    linarith
  rw [← sqrt_eq_rpow]
  exact le_sqrt_of_sq_le h6

theorem card_killed (hLJ : L ≤ J) : #{y : ZMod (q^J) | (q:ZMod (q^J))^L*y = 0} = q^L := by
  have h := Nat.card_congr (FiniteMath.LawEvery.Small.gridEquiv (q := q) hLJ).toEquiv
  rw [Nat.card_zmod] at h
  rw [h,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  rw [FiniteMath.LawEvery.Small.mem_low,nsmul_eq_mul]
  push_cast
  rfl

theorem claim_three (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hx : x₁ ≠ x₂)
    (hr : PadicInt.toZMod (x x₁) ≠ PadicInt.toZMod (x x₂)) (hLJ : L ≤ J) {T : ℕ}
    (hT : 4*(q:ℝ)^(2*L)*L*log q/(8*(2*w x₁*w x₂)/(q:ℝ)^2) ≤ T) (z : ZMod (q^J)) :
    ∑ y with (q:ZMod (q^J))^L*y = 0, cap₀ (8*(2*w x₁*w x₂)/(q:ℝ)^2) x x₁ x₂ J (z+y)^T ≤ 2 := by
  set σ' := 8*(2*w x₁*w x₂)/(q:ℝ)^2 with hσ'
  have hσ := (sigma_range hw hs hx).1
  have hq := q_pos (q := q)
  have hσ0 : 0 < σ' := by rw [hσ']; positivity
  have hqL : (0:ℝ) < (q:ℝ)^L := by positivity
  set S : Finset (ZMod (q^J)) := {y | (q:ZMod (q^J))^L*y = 0}
  have h0 : (0:ZMod (q^J)) ∈ S := mem_filter.mpr ⟨mem_univ _,mul_zero _⟩
  obtain ⟨y₀,hy₀,hmin⟩ := S.exists_min_image (fun y => nearest (diff x x₁ x₂ J*(z+y))) ⟨0,h0⟩
  have far : ∀ y ∈ S.erase y₀, cap₀ σ' x x₁ x₂ J (z+y)^T ≤ ((q:ℝ)^L)⁻¹ := by
    intro y hy
    obtain ⟨hne,hyS⟩ := mem_erase.mp hy
    have k1 : (q:ZMod (q^J))^L*(y-y₀) = 0 := by
      rw [mul_sub,(mem_filter.mp hyS).2,(mem_filter.mp hy₀).2,sub_zero]
    have k2 : diff x x₁ x₂ J*(y-y₀) ≠ 0 := by
      rw [Ne,(diff_unit hr).mul_right_eq_zero,sub_eq_zero]; exact hne
    have k3 := killed_nearest (pow_pos (Fact.out : q.Prime).pos L) k2 (by
      push_cast; rw [mul_left_comm,k1,mul_zero])
    have k4 := nearest_sub (diff x x₁ x₂ J*(z+y)) (diff x x₁ x₂ J*(z+y₀))
    rw [← mul_sub,add_sub_add_left_eq_sub] at k4
    have k5 := hmin y hyS
    push_cast at k3
    have k6 : 1/(q:ℝ)^L/2 ≤ nearest (diff x x₁ x₂ J*(z+y)) := by linarith
    have k7 := pow_le_pow_left₀ (by positivity) k6 2
    have k8 : cap₀ σ' x x₁ x₂ J (z+y) ≤ exp (-(σ'/(4*(q:ℝ)^(2*L)))) := by
      refine le_trans ?_ (add_one_le_exp _)
      unfold cap₀
      have := mul_le_mul_of_nonneg_left k7 hσ0.le
      have e : σ'*(1/(q:ℝ)^L/2)^2 = σ'/(4*(q:ℝ)^(2*L)) := by rw [pow_mul' (q:ℝ) 2 L]; field_simp; ring
      linarith
    refine (pow_le_pow_left₀ (cap_range hw hs hx _).1.le k8 T).trans ?_
    rw [← exp_natCast_mul]
    have k9 : ((q:ℝ)^L)⁻¹ = exp (-(L*log q)) := by
      rw [exp_neg,exp_natCast_mul,exp_log hq]
    rw [k9]
    apply exp_le_exp.mpr
    rw [div_le_iff₀ hσ0] at hT
    have : (L:ℝ)*log q ≤ T*(σ'/(4*(q:ℝ)^(2*L))) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hcard : (#(S.erase y₀) : ℝ) ≤ (q:ℝ)^L := by
    have := (card_erase_le (s := S) (a := y₀)).trans (card_killed hLJ).le
    exact_mod_cast this
  rw [← add_sum_erase _ _ hy₀]
  have h1 := pow_le_one₀ (n := T) (cap_range (x := x) hw hs hx (z+y₀)).1.le (cap_range hw hs hx _).2
  have h2 : ∑ y ∈ S.erase y₀, cap₀ σ' x x₁ x₂ J (z+y)^T ≤ 1 := by
    calc _ ≤ ∑ _y ∈ S.erase y₀, ((q:ℝ)^L)⁻¹ := sum_le_sum far
      _ = #(S.erase y₀)*((q:ℝ)^L)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (q:ℝ)^L*((q:ℝ)^L)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := mul_inv_cancel₀ hqL.ne'
  linarith

end Phi
end JSS.Constants
