module

public import Review.WalkMoreProof.Base
public import Review.WalkMoreProof.Ratio
public import Review.WalkExtraProof.EqualRow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Moments of the two factors and rows of equal steps

The image laws turn averages over the circle into integrals against the densities. One
sign change of the difference of the densities then compares the moments.
-/

noncomputable section
namespace FiniteMath.WalkMore

open MeasureTheory Set Real Filter
open scoped Classical Topology
open LazyWalk (Bit Step sign jump weight)

variable {p : ℝ}

theorem moment_integrable {g f : ℝ → ℝ} (hg : Continuous g) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x)
    (law : uniform.map g = volume.withDensity fun x => ENNReal.ofReal (f x)) (n : ℕ) :
    Integrable (fun x => x^n * f x) := by
  have h : Integrable (fun x => x^n) (uniform.map g) := by
    rw [integrable_map_measure (by fun_prop) hg.aemeasurable]
    exact ((hg.pow n).integrableOn_Icc : IntegrableOn (fun u => g u^n) (Icc 0 1))
  rw [law, integrable_withDensity_iff hf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (h0 _)] using h

theorem moment_eq {g f : ℝ → ℝ} (hg : Continuous g) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (law : uniform.map g = volume.withDensity fun x => ENNReal.ofReal (f x)) (n : ℕ) :
    ∫ x, x^n * f x = ∫ u in (0:ℝ)..1, g u^n := by
  have h := integral_map (μ := uniform) hg.aemeasurable
    (f := fun x => x^n) (by fun_prop)
  rw [law, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul, mul_comm]

def fairMoment (n : ℕ) : ℝ := ∫ x, x^n * fairDensity x

def lazyMoment (p : ℝ) (n : ℕ) : ℝ := ∫ x, x^n * lazyDensity p x

theorem fairFactor_continuous : Continuous fairFactor := by unfold fairFactor; fun_prop

theorem lazyFactor_continuous (p : ℝ) : Continuous (lazyFactor p) := by
  unfold lazyFactor; fun_prop

theorem fairMoment_eq (n : ℕ) : fairMoment n = 2/π * WalkExtra.fairInt n := by
  rw [fairMoment, moment_eq fairFactor_continuous fairDensity_measurable fairDensity_nonneg
    fair_law n]
  have hpi := pi_pos.ne'
  have hc : Continuous fun t => |cos t|^n := by fun_prop
  have h1 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t => |cos t|^n) π
  have per : Function.Periodic (fun t => |cos t|^n) π := fun x => by
    simp only [cos_add_pi, abs_neg]
  have h2 := per.intervalIntegral_add_eq 0 π
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 π) (hc.intervalIntegrable π (2*π))
  rw [WalkExtra.fair_circle] at h3
  rw [mul_zero, mul_one] at h1
  rw [zero_add, ← two_mul] at h2
  simp only [fairFactor]
  field_simp
  linarith

theorem lazyMoment_eq (hp : 0 < p) (n : ℕ) : lazyMoment p n = 2/π * WalkExtra.lazyInt p n := by
  rw [lazyMoment, moment_eq (lazyFactor_continuous p) (lazyDensity_measurable p)
    (lazyDensity_nonneg p) (lazy_law hp) n]
  have hpi := pi_pos.ne'
  have h1 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t => (1 - 2*p + 2*p*cos t)^n) (2*π)
  rw [mul_zero, mul_one, WalkExtra.lazy_circle] at h1
  simp only [lazyFactor_eq]
  field_simp
  linarith

theorem fairMoment_nonneg (n : ℕ) : 0 ≤ fairMoment n := by
  rw [fairMoment, moment_eq fairFactor_continuous fairDensity_measurable fairDensity_nonneg
    fair_law n]
  exact intervalIntegral.integral_nonneg zero_le_one fun u _ => pow_nonneg (abs_nonneg _) n

theorem second (hp : 0 < p) : fairMoment 2 = 1/2 ∧ lazyMoment p 2 = pairMass p := by
  have hpi := pi_pos.ne'
  rw [fairMoment_eq, lazyMoment_eq hp, (WalkExtra.second_moments p).1,
    (WalkExtra.second_moments p).2, pairMass]
  constructor <;> field_simp

theorem gap (hp : 0 < p) (hle : p ≤ 1/4) {D : ℝ} (h0 : 0 ≤ D) (hD : D ≤ 1 / √(8*p)) {n : ℕ}
    (hn : 2 < n) :
    (1 - 4*p)^(n-2) * (lazyMoment p 2 - D * fairMoment 2) < lazyMoment p n - D * fairMoment n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  rw [show m + 3 - 2 = m + 1 by omega]
  set a := 1 - 4*p with ha
  have ha0 : 0 ≤ a := by linarith
  have ic (n : ℕ) := moment_integrable fairFactor_continuous fairDensity_measurable
    fairDensity_nonneg fair_law n
  have ig (n : ℕ) := moment_integrable (lazyFactor_continuous p) (lazyDensity_measurable p)
    (lazyDensity_nonneg p) (lazy_law hp) n
  have id (n : ℕ) : Integrable fun x => x^n * lazyDensity p x - D * (x^n * fairDensity x) :=
    (ig n).sub ((ic n).const_mul D)
  have iv (n : ℕ) : ∫ x, (x^n * lazyDensity p x - D * (x^n * fairDensity x)) =
      lazyMoment p n - D * fairMoment n := by
    rw [integral_sub (ig n) ((ic n).const_mul D), integral_const_mul]
    rfl
  let F : ℝ → ℝ := fun x =>
    x^2 * (x^(m+1) - a^(m+1)) * (lazyDensity p x - D * fairDensity x)
  have hF : F = fun x => (x^(m+3) * lazyDensity p x - D * (x^(m+3) * fairDensity x)) -
      a^(m+1) * (x^2 * lazyDensity p x - D * (x^2 * fairDensity x)) := by
    funext x; simp only [F]; ring
  have hi : Integrable F := by
    rw [hF]
    exact (id _).sub ((id _).const_mul _)
  have hv : ∫ x, F x = (lazyMoment p (m+3) - D * fairMoment (m+3)) -
      a^(m+1) * (lazyMoment p 2 - D * fairMoment 2) := by
    rw [hF, integral_sub (id _) ((id _).const_mul _), integral_const_mul, iv, iv]
  have pos (x : ℝ) (hx : x ∈ Ioo a 1) : 0 < F x := by
    refine mul_pos (mul_pos (pow_pos (ha0.trans_lt hx.1) 2) ?_) (above hp hle hD hx)
    exact sub_pos.mpr (pow_lt_pow_left₀ hx.1 ha0 (by omega))
  have nonneg : 0 ≤ F := by
    intro x
    rcases lt_or_ge x a with h | h
    · rcases lt_or_ge x 0 with hx | hx
      · have h1 : fairDensity x = 0 := ite_eq_right fun h => hx.not_ge h.1
        have h2 : lazyDensity p x = 0 := ite_eq_right fun h' => h.not_ge h'.1
        simp only [F, h1, h2, mul_zero, sub_zero, Pi.zero_apply, le_refl]
      · refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) ?_)
          (below p h0 h)
        exact sub_nonpos.mpr (pow_le_pow_left₀ hx h.le _)
    · rcases h.eq_or_lt with h | h
      · simp only [F, ← h, sub_self, mul_zero, zero_mul, Pi.zero_apply, le_refl]
      · rcases lt_trichotomy x 1 with h1 | h1 | h1
        · exact (pos x ⟨h, h1⟩).le
        · have e1 : fairDensity x = 0 := by simp [fairDensity, h1]
          have e2 : lazyDensity p x = 0 := by simp [lazyDensity, h1]
          simp only [F, e1, e2, mul_zero, sub_zero, Pi.zero_apply, le_refl]
        · have e1 : fairDensity x = 0 := ite_eq_right fun h => h1.not_ge h.2
          have e2 : lazyDensity p x = 0 := ite_eq_right fun h => h1.not_ge h.2
          simp only [F, e1, e2, mul_zero, sub_zero, Pi.zero_apply, le_refl]
  have key : 0 < ∫ x, F x := by
    rw [integral_pos_iff_support_of_nonneg nonneg hi]
    refine lt_of_lt_of_le ?_ (measure_mono fun x hx => (pos x hx).ne')
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  rw [hv] at key
  linarith

theorem moments_limit (hp : 0 < p) (hle : p ≤ 1/4) :
    Tendsto (fun n => lazyMoment p n / fairMoment n) atTop (𝓝 (1 / √(8*p))) := by
  have h := (WalkExtra.ratio_limit hp hle).inv₀ (sqrt_pos.mpr (by positivity)).ne'
  rw [← one_div] at h
  refine h.congr fun n => ?_
  have : (2/π) ≠ 0 := by positivity
  rw [fairMoment_eq, lazyMoment_eq hp, mul_div_mul_left _ _ this, inv_div]

/-! ### Rows -/

variable {I : Type} [Fintype I]

/-- The steps a as a matrix with one row. -/
def row (a : I → ℚ) : Matrix Unit I ℚ := Matrix.of fun _ i => a i

theorem row_hit (a : I → ℚ) (z : I → ℤ) (c : ℚ) :
    (row a).mulVec (fun i => (z i : ℚ)) = (fun _ => c) ↔ ∑ i, a i * z i = c := by
  rw [funext_iff]
  simp only [row, Matrix.mulVec, dotProduct, Matrix.of_apply, forall_const]

def rowSign (a : I → ℚ) (b : ℝ) : ℝ :=
  (Fintype.card {x : I → Bit // ((∑ i, a i * sign (x i) : ℚ) : ℝ) = b} : ℝ) /
    2 ^ Fintype.card I

def rowLazy (p : ℝ) (a : I → ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) * (if ∑ i, a i * jump (y i) = 0 then 1 else 0)

theorem rowSign_eq (a : I → ℚ) (c : ℚ) :
    rowSign a c = LazyWalk.signMass (row a) (fun _ => c) := by
  rw [← signMass_cast, signMass, rowSign]
  congr 2
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [solves_cast, row_hit a (fun i => sign (x i)) c, Rat.cast_inj]

theorem rowLazy_eq (p : ℝ) (a : I → ℚ) : rowLazy p a = LazyWalk.lazyMass p (row a) := by
  rw [rowLazy, LazyWalk.lazyMass]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := row_hit a (fun i => jump (y i)) 0
  rw [show (fun _ : Unit => (0:ℚ)) = 0 from rfl] at h
  simp only [h]

theorem rows (hp : 0 < p) (a : I → ℚ) (b : ℝ) (equal : WalkExtra.EqualSteps (row a)) :
    rowSign a b ≤ fairMoment (WalkExtra.length (row a)) ∧
    (Even (WalkExtra.length (row a)) → rowSign a 0 = fairMoment (WalkExtra.length (row a))) ∧
    rowLazy p a = lazyMoment p (WalkExtra.length (row a)) := by
  have hpi := pi_pos
  refine ⟨?_, fun even => ?_, ?_⟩
  · by_cases h : ∃ x : I → Bit, ((∑ i, a i * sign (x i) : ℚ) : ℝ) = b
    · obtain ⟨x, rfl⟩ := h
      rw [rowSign_eq, fairMoment_eq, div_mul_eq_mul_div, le_div_iff₀ hpi]
      linarith [WalkExtra.signMass_le equal fun _ => ∑ i, a i * sign (x i)]
    · have : IsEmpty {x : I → Bit // ((∑ i, a i * sign (x i) : ℚ) : ℝ) = b} :=
        ⟨fun x => h ⟨x.1, x.2⟩⟩
      rw [rowSign, Fintype.card_eq_zero, Nat.cast_zero, zero_div]
      exact fairMoment_nonneg _
  · have h := rowSign_eq a 0
    rw [Rat.cast_zero, show (fun _ : Unit => (0:ℚ)) = 0 from rfl] at h
    rw [h, fairMoment_eq, ← WalkExtra.signMass_even equal even]
    field_simp
  · rw [rowLazy_eq, lazyMoment_eq hp, ← WalkExtra.lazyMass_eq p equal]
    field_simp

end FiniteMath.WalkMore
