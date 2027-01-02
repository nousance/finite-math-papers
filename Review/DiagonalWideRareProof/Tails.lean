module

public import Review.DiagonalWideProof.Gauss

@[expose] public section

/-! # Two-sided bounds for the tails of a chi-square law -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRare
open Finset MeasureTheory Filter Topology
open DiagonalWide (chi gau_mass gau_int gau)
open scoped Classical

/-- The Chernoff exponent of the chi-square law with k degrees of freedom at x. -/
def Ch (k x : ℝ) : ℝ := (x - k - k * Real.log (x / k)) / 2

theorem Ch_lower {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : (x - k) ^ 2 / (4 * (x + k)) ≤ Ch k x := by
  have hy : 0 < x / k := by positivity
  have s0 := Real.sqrt_pos.mpr hy
  have s2 := Real.sq_sqrt hy.le
  set s := √(x / k) with hs
  have l : Real.log (x / k) ≤ 2 * (s - 1) := by
    have := Real.log_le_sub_one_of_pos s0
    rw [hs, Real.log_sqrt hy.le, ← hs] at this; linarith
  have ex : x = k * s ^ 2 := by rw [s2]; field_simp
  have h1 : k * Real.log (x / k) ≤ k * (2 * (s - 1)) := mul_le_mul_of_nonneg_left l hk.le
  unfold Ch
  refine le_trans ?_ (div_le_div_of_nonneg_right (show k * (s - 1) ^ 2 ≤ x - k - k * Real.log (x / k) by nlinarith) (by norm_num))
  rw [div_le_iff₀ (by positivity), ex]
  have : 0 ≤ k ^ 2 * ((s - 1) ^ 2 * (s - 1) ^ 2) := by positivity
  nlinarith

theorem Ch_upper {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : Ch k x ≤ (x - k) ^ 2 / (2 * x) := by
  have hy : 0 < x / k := by positivity
  have l := Real.one_sub_inv_le_log_of_pos hy
  have h1 := mul_le_mul_of_nonneg_left l hk.le
  unfold Ch
  have e : (x - k) ^ 2 / (2 * x) = (x - k - k * (1 - (x / k)⁻¹)) / 2 := by field_simp
  rw [e]; linarith

variable {k : ℕ}

theorem sq_meas : Measurable fun g : Fin k → ℝ => ∑ i, g i ^ 2 := by fun_prop

theorem intg {b : ℝ} (hb : 0 < b) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ t, |ψ t| ≤ M) :
    Integrable fun g : Fin k → ℝ => Real.exp (-(b * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2) := by
  have h : Integrable (fun y : Fin k → ℝ => ∏ i, Real.exp (-b * y i ^ 2)) :=
    Integrable.fintype_prod (f := fun _ (x : ℝ) => Real.exp (-b * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hb
  have e : (fun y : Fin k → ℝ => ∏ i, Real.exp (-b * y i ^ 2)) = fun g => Real.exp (-(b * ∑ i, g i ^ 2)) := by
    funext g; rw [← Real.exp_sum, ← mul_sum]; congr 1; ring
  rw [e] at h
  refine (h.bdd_mul (c := M) (hψ.comp sq_meas).aestronglyMeasurable (Eventually.of_forall fun g => ?_)).congr (Eventually.of_forall fun g => ?_)
  · rw [Real.norm_eq_abs]; exact hM _
  · exact mul_comm _ _

theorem root_pos : 0 < √(2 * Real.pi) ^ k := by have := Real.pi_pos; positivity

theorem gmass {b : ℝ} (hb : 0 < b) : (√(2 * Real.pi) ^ k)⁻¹ * ∫ g : Fin k → ℝ, Real.exp (-(b * ∑ i, g i ^ 2)) =
    Real.exp (-(k / 2 * Real.log (2 * b))) := by
  have e : ∀ g : Fin k → ℝ, Real.exp (-(b * ∑ i, g i ^ 2)) = ∏ i, Real.exp (-b * g i ^ 2) := fun g => by
    rw [← Real.exp_sum, ← mul_sum]; congr 1; ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_pow fun x : ℝ => Real.exp (-b * x ^ 2), integral_gaussian, Fintype.card_fin, ← inv_pow, ← mul_pow,
    ← Real.sqrt_inv, ← Real.sqrt_mul (by have := Real.pi_pos; positivity)]
  have p := Real.pi_pos
  have : (2 * Real.pi)⁻¹ * (Real.pi / b) = (2 * b)⁻¹ := by field_simp
  rw [this, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by positivity), Real.log_inv]
  congr 1; ring

theorem chi_mono {ψ φ : ℝ → ℝ} (h1 : Measurable ψ) (h2 : Measurable φ) {M : ℝ} (hM : ∀ t, |ψ t| ≤ M) {M' : ℝ} (hM' : ∀ t, |φ t| ≤ M')
    (h : ∀ t, 0 ≤ t → ψ t ≤ φ t) : chi k ψ ≤ chi k φ := by
  unfold chi
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 root_pos.le)
  refine integral_mono (intg (by norm_num) h1 hM) (intg (by norm_num) h2 hM') fun g => ?_
  exact mul_le_mul_of_nonneg_left (h _ (sum_nonneg fun i _ => sq_nonneg _)) (Real.exp_pos _).le

/-- The indicator of a set of reals. -/
def ind (S : Set ℝ) (t : ℝ) : ℝ := if t ∈ S then 1 else 0

theorem ind_meas {S : Set ℝ} (hS : MeasurableSet S) : Measurable (ind S) := Measurable.ite hS measurable_const measurable_const
theorem ind_abs (S : Set ℝ) (t : ℝ) : |ind S t| ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_nonneg (S : Set ℝ) (t : ℝ) : 0 ≤ ind S t := by unfold ind; split_ifs <;> simp

/-- Chernoff's bound, for both tails. -/
theorem chernoff (hk : 0 < k) {x : ℝ} (hx : 0 < x) {S : Set ℝ} (hS : MeasurableSet S) (h : ∀ s ∈ S, 0 ≤ (x - k) * (s - x)) :
    chi k (ind S) ≤ Real.exp (-Ch k x) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  set t := (1 - k / x) / 2 with ht
  have b0 : 0 < k / x / 2 := by positivity
  have i1 := intg (k := k) (b := 1 / 2) (by norm_num) (ind_meas hS) (ind_abs S)
  have i2 := intg (k := k) b0 (ψ := fun _ => 1) measurable_const (M := 1) (by simp)
  simp only [mul_one] at i2
  have le : ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ind S (∑ i, g i ^ 2) ≤
      ∫ g : Fin k → ℝ, Real.exp (-(t * x)) * Real.exp (-(k / x / 2 * ∑ i, g i ^ 2)) := by
    refine integral_mono i1 (i2.const_mul _) fun g => ?_
    change Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ind S (∑ i, g i ^ 2) ≤ Real.exp (-(t * x)) * Real.exp (-(k / x / 2 * ∑ i, g i ^ 2))
    set s := ∑ i, g i ^ 2
    rw [← Real.exp_add]
    unfold ind; split_ifs with c
    · rw [mul_one, Real.exp_le_exp]
      have h1 := h s c
      have : 0 ≤ t * (s - x) := by
        have e : t * (s - x) = (x - k) * (s - x) * (1 / (2 * x)) := by rw [ht]; field_simp
        rw [e]; positivity
      have e2 : k / x / 2 = 1 / 2 - t := by rw [ht]; ring
      rw [e2]; nlinarith
    · rw [mul_zero]; exact (Real.exp_pos _).le
  rw [integral_const_mul] at le
  have m := gmass (k := k) b0
  calc chi k (ind S) ≤ (√(2 * Real.pi) ^ k)⁻¹ * (Real.exp (-(t * x)) * ∫ g : Fin k → ℝ, Real.exp (-(k / x / 2 * ∑ i, g i ^ 2))) :=
        mul_le_mul_of_nonneg_left le (inv_nonneg.2 root_pos.le)
    _ = Real.exp (-(t * x)) * Real.exp (-(k / 2 * Real.log (2 * (k / x / 2)))) := by rw [← m]; ring
    _ = Real.exp (-Ch k x) := by
        rw [← Real.exp_add]; congr 1
        have : Real.log (2 * (k / x / 2)) = -Real.log (x / k) := by rw [← Real.log_inv]; congr 1; field_simp
        rw [this, ht, Ch]; field_simp; ring

/-- Rescaling the Gaussian vector. -/
theorem scale {σ : ℝ} (hσ : 0 < σ) (ψ : ℝ → ℝ) : chi k ψ =
    σ ^ k * ((√(2 * Real.pi) ^ k)⁻¹ * ∫ g : Fin k → ℝ, Real.exp (-(σ ^ 2 / 2 * ∑ i, g i ^ 2)) * ψ (σ ^ 2 * ∑ i, g i ^ 2)) := by
  have h := Measure.integral_comp_smul (volume : Measure (Fin k → ℝ)) (fun g => Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2)) σ
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, Module.finrank_fin_fun] at h
  have e : ∀ g : Fin k → ℝ, Real.exp (-(σ ^ 2 / 2 * ∑ i, g i ^ 2)) * ψ (σ ^ 2 * ∑ i, g i ^ 2) =
      Real.exp (-(1 / 2 * (σ ^ 2 * ∑ i, g i ^ 2))) * ψ (σ ^ 2 * ∑ i, g i ^ 2) := fun g => by congr 3; ring
  simp only [e]; rw [h, abs_of_pos (by positivity), chi]
  have := (pow_pos hσ k).ne'
  field_simp

/-- Lower bound by a change of variance. -/
theorem lower (hk : 0 < k) {u : ℝ} (hu : 0 < u) (h1 : 864 ≤ (k : ℝ)) (h2 : 384 * (k : ℝ) ≤ u ^ 2) :
    1 / 2 * Real.exp (-(3 / 2 * u ^ 2 / (k + 3 / 2 * u))) ≤ chi k (ind (Set.Icc (k + u) (k + 2 * u))) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  set w := (k + 3 / 2 * u) / k with hw
  have w0 : 0 < w := by positivity
  have w1 : 1 ≤ w := by rw [hw, le_div_iff₀ k0]; linarith
  set S := Set.Icc ((k : ℝ) + u) (k + 2 * u) with hS
  have mS : MeasurableSet S := measurableSet_Icc
  have s0 : 0 < √w := Real.sqrt_pos.2 w0
  have s2 : √w ^ 2 = w := Real.sq_sqrt w0.le
  have mw : Measurable fun s => ind S (w * s) := (ind_meas mS).comp (measurable_const_mul w)
  -- the event has probability at least one half after the change of variance
  have half : 1 / 2 ≤ chi k fun s => ind S (w * s) := by
    have xp : 0 < (k + 2 * u) / w := by positivity
    have xm : 0 < (k + u) / w := by positivity
    have ep : (k + 2 * u) / w = k + u * k / (2 * k + 3 * u) := by rw [hw]; field_simp; ring
    have em : (k + u) / w = k - u * k / (2 * k + 3 * u) := by rw [hw]; field_simp; ring
    set z := u * k / (2 * k + 3 * u) with hz
    have z0 : 0 < z := by positivity
    have zk : z ≤ k := by rw [hz, div_le_iff₀ (by positivity)]; nlinarith
    have big : 24 * k ≤ z ^ 2 := by
      rw [hz, div_pow, le_div_iff₀ (by positivity), mul_pow]
      have : (2 * k + 3 * u) ^ 2 ≤ 8 * k ^ 2 + 18 * u ^ 2 := by nlinarith [sq_nonneg (2 * (k : ℝ) - 3 * u)]
      have a1 : 192 * (k : ℝ) * k ^ 2 ≤ k ^ 2 * (u ^ 2 / 2) := by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (k : ℝ))]
      have a2 : 432 * (k * u ^ 2) ≤ k ^ 2 * (u ^ 2 / 2) := by nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k : ℝ) * u ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 24 * (k : ℝ))]
    have q : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    have Cp : 2 ≤ Ch k ((k + 2 * u) / w) := by
      refine le_trans ?_ (Ch_lower k0 xp)
      rw [ep, le_div_iff₀ (by linarith)]; nlinarith
    have Cm : 2 ≤ Ch k ((k + u) / w) := by
      refine le_trans ?_ (Ch_lower k0 xm)
      rw [em, le_div_iff₀ (by linarith)]; nlinarith
    have cp := chernoff hk xp (S := Set.Ici ((k + 2 * u) / w)) measurableSet_Ici fun s hs => by
      have : (k + 2 * u) / w ≤ s := hs
      exact mul_nonneg (by rw [ep]; linarith) (by linarith)
    have cm := chernoff hk xm (S := Set.Iic ((k + u) / w)) measurableSet_Iic fun s hs => by
      have : s ≤ (k + u) / w := hs
      exact mul_nonneg_of_nonpos_of_nonpos (by rw [em]; linarith) (by linarith)
    have cp' := cp.trans ((Real.exp_le_exp.2 (neg_le_neg Cp)).trans q)
    have cm' := cm.trans ((Real.exp_le_exp.2 (neg_le_neg Cm)).trans q)
    have one : chi k (fun _ => 1) = 1 := by
      simp only [chi, mul_one]; rw [gau_mass, Fintype.card_fin, inv_mul_cancel₀ root_pos.ne']
    have i0 := intg (k := k) (b := 1 / 2) (by norm_num) mw (fun t => ind_abs S _)
    have i1 := intg (k := k) (b := 1 / 2) (by norm_num) (ind_meas (S := Set.Ici ((k + 2 * u) / w)) measurableSet_Ici) (ind_abs _)
    have i2 := intg (k := k) (b := 1 / 2) (by norm_num) (ind_meas (S := Set.Iic ((k + u) / w)) measurableSet_Iic) (ind_abs _)
    have i3 := intg (k := k) (b := 1 / 2) (by norm_num) (ψ := fun _ => 1) measurable_const (M := 1) (by simp)
    have tot : chi k (fun _ => 1) ≤ chi k (fun s => ind S (w * s)) + chi k (ind (Set.Ici ((k + 2 * u) / w))) + chi k (ind (Set.Iic ((k + u) / w))) := by
      unfold chi
      have add3 := (integral_add (i0.add i1) i2).trans (congrArg (· + ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) *
        ind (Set.Iic ((k + u) / w)) (∑ i, g i ^ 2)) (integral_add i0 i1))
      rw [← mul_add, ← mul_add]
      refine le_of_le_of_eq ?_ (congrArg _ add3)
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 root_pos.le)
      refine integral_mono i3 ((i0.add i1).add i2) fun g => ?_
      change Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * 1 ≤ Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ind S (w * ∑ i, g i ^ 2) +
        Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ind (Set.Ici ((k + 2 * u) / w)) (∑ i, g i ^ 2) +
        Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ind (Set.Iic ((k + u) / w)) (∑ i, g i ^ 2)
      set s := ∑ i, g i ^ 2
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have n1 := ind_nonneg S (w * s)
      have n2 := ind_nonneg (Set.Ici ((k + 2 * u) / w)) s
      have n3 := ind_nonneg (Set.Iic ((k + u) / w)) s
      by_cases c1 : (k + 2 * u) / w ≤ s
      · have : ind (Set.Ici ((k + 2 * u) / w)) s = 1 := if_pos c1
        linarith
      by_cases c2 : s ≤ (k + u) / w
      · have : ind (Set.Iic ((k + u) / w)) s = 1 := if_pos c2
        linarith
      push Not at c1 c2
      rw [lt_div_iff₀ w0] at c1; rw [div_lt_iff₀ w0] at c2
      have : ind S (w * s) = 1 := if_pos ⟨by nlinarith, by nlinarith⟩
      linarith
    linarith
  rw [scale s0 (ind S)]; simp only [s2]
  set b := (k + 2 * u) / w with hb
  have i0 := intg (k := k) (b := 1 / 2) (by norm_num) mw (fun t => ind_abs S _)
  have i1 := intg (k := k) (b := w / 2) (by positivity) mw (fun t => ind_abs S _)
  have le : Real.exp (-((w - 1) / 2 * b)) * ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ind S (w * ∑ i, g i ^ 2) ≤
      ∫ g : Fin k → ℝ, Real.exp (-(w / 2 * ∑ i, g i ^ 2)) * ind S (w * ∑ i, g i ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono (i0.const_mul _) i1 fun g => ?_
    change Real.exp (-((w - 1) / 2 * b)) * (Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ind S (w * ∑ i, g i ^ 2)) ≤
      Real.exp (-(w / 2 * ∑ i, g i ^ 2)) * ind S (w * ∑ i, g i ^ 2)
    set s := ∑ i, g i ^ 2
    rw [← mul_assoc, ← Real.exp_add]
    by_cases c : w * s ∈ S
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (ind_nonneg _ _)
      have : s ≤ b := by rw [hb, le_div_iff₀ w0]; linarith [c.2]
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ (w - 1) / 2)]
    · have : ind S (w * s) = 0 := if_neg c
      rw [this, mul_zero, mul_zero]
  have le2 : Real.exp (-((w - 1) / 2 * b)) * chi k (fun s => ind S (w * s)) ≤
      (√(2 * Real.pi) ^ k)⁻¹ * ∫ g : Fin k → ℝ, Real.exp (-(w / 2 * ∑ i, g i ^ 2)) * ind S (w * ∑ i, g i ^ 2) := by
    unfold chi; rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left le (inv_nonneg.2 root_pos.le)
  have sk : √w ^ k = Real.exp (k / 2 * Real.log w) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul w0.le, Real.rpow_def_of_pos w0]; congr 1; ring
  have lg := Real.one_sub_inv_le_log_of_pos w0
  have ex : -(3 / 2 * u ^ 2 / (k + 3 / 2 * u)) ≤ k / 2 * Real.log w + -((w - 1) / 2 * b) := by
    have := mul_le_mul_of_nonneg_left lg (by positivity : (0 : ℝ) ≤ k / 2)
    refine le_trans (le_of_eq ?_) (add_le_add_left this _)
    rw [hb, hw]; field_simp; ring
  calc 1 / 2 * Real.exp (-(3 / 2 * u ^ 2 / (k + 3 / 2 * u))) ≤ chi k (fun s => ind S (w * s)) * Real.exp (k / 2 * Real.log w + -((w - 1) / 2 * b)) :=
        mul_le_mul half (Real.exp_le_exp.2 ex) (Real.exp_pos _).le (by linarith)
    _ = √w ^ k * (Real.exp (-((w - 1) / 2 * b)) * chi k (fun s => ind S (w * s))) := by rw [Real.exp_add, sk]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left le2 (by positivity)

end DiagonalRare
