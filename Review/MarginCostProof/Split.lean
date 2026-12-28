module

public import Review.MarginCostProof.Circle

@[expose] public section

/-! # Separating the row phases from the column phases

With exponential weights the sum over the entries of a table is a product of
one sum over the rows and one sum over the columns. Up to a small loss in the
exponent the double integral is therefore a product of one-dimensional ones. -/

noncomputable section
namespace MarginCost
open Finset MeasureTheory
open scoped Real

/-- The sum of the phases of a family of points on the circle. -/
def total {m : ℕ} (y : Fin m → T) : ℂ := ∑ i, e (y i)

@[fun_prop] lemma continuous_total {m : ℕ} : Continuous (total (m := m)) := by
  unfold total; fun_prop

lemma total_shift {m : ℕ} (y : Fin m → T) (s : T) :
    total (fun i => y i + s) = e s * total y := by
  simp [total, e_add, mul_sum, mul_comm]

lemma total_norm_le {m : ℕ} (y : Fin m → T) : ‖total y‖ ≤ m := by
  refine (norm_sum_le _ _).trans ?_
  simp [e_norm]

lemma exists_phase (z : ℂ) : ∃ s : T, (‖z‖ : ℂ) = e s * z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  refine ⟨((-(z.arg / (2 * π)) : ℝ) : T), ?_⟩
  rw [e_coe]
  have h := Complex.norm_mul_exp_arg_mul_I z
  have : (2 * π * -(z.arg / (2 * π)) : ℝ) = -z.arg := by
    have := Real.pi_pos.ne'; field_simp
  rw [this]
  conv_rhs => rw [← h]
  rw [mul_comm, mul_assoc, ← Complex.exp_add]
  simp

/-- Averaging one common phase recovers the modulus up to a polynomial factor. -/
lemma modulus_average {w : ℝ} (hw : 0 ≤ w) (z : ℂ) (B : ℝ) (hz : ‖z‖ ≤ B) :
    Real.exp (-(w * (B - ‖z‖))) ≤ 2 * Real.exp 8 * (1 + w * B) *
      ∫ s : T, Real.exp (-(w * (B - (e s * z).re))) := by
  obtain ⟨a, ha⟩ := exists_phase z
  have shift : ∫ s : T, Real.exp (-(w * (B - (e s * z).re))) =
      ∫ s : T, Real.exp (-(w * (B - (e s * ‖z‖).re))) := by
    rw [← integral_add_right_eq_self _ a]
    congr 1; funext s
    rw [e_add, mul_assoc, ← ha]
  have wz : 0 ≤ w * ‖z‖ := by positivity
  have fac : ∫ s : T, Real.exp (-(w * (B - (e s * ‖z‖).re))) =
      Real.exp (-(w * (B - ‖z‖))) * J (w * ‖z‖) := by
    unfold J
    rw [← integral_const_mul]
    congr 1; funext s
    rw [← Real.exp_add]
    congr 1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [shift, fac]
  have low := J_lower wz
  have one : 1 ≤ 2 * Real.exp 8 * (1 + w * B) * J (w * ‖z‖) := by
    have h1 : 0 < 1 + w * ‖z‖ := by linarith
    calc (1 : ℝ) = 2 * Real.exp 8 * (1 + w * ‖z‖) * (Real.exp (-8) / 2 / (1 + w * ‖z‖)) := by
          have : Real.exp 8 * Real.exp (-8) = 1 := by rw [← Real.exp_add]; simp
          field_simp
          linarith
      _ ≤ _ := by
          have : 0 ≤ 1 + w * B := h1.le.trans (by gcongr)
          gcongr
  nlinarith [Real.exp_pos (-(w * (B - ‖z‖)))]

/-- The integral over one side. -/
def side (m : ℕ) (w : ℝ) : ℝ := ∫ y : Fin m → T, Real.exp (-(w * (m - ‖total y‖)))

lemma side_nonneg (m : ℕ) (w : ℝ) : 0 ≤ side m w := integral_nonneg fun _ => (Real.exp_pos _).le

lemma flat_side (m : ℕ) (w : ℝ) :
    ∫ y : Fin m → T, Real.exp (-(w * (m - (total y).re))) = J w ^ m := by
  have := integral_fintype_prod_volume_eq_pow (𝕜 := ℝ) (ι := Fin m)
    (fun x : T => Real.exp (-(w * (1 - (e x).re))))
  rw [Fintype.card_fin] at this
  rw [J, ← this]
  congr 1; funext y
  rw [← Real.exp_sum]
  congr 1
  simp [total, sum_neg_distrib, ← mul_sum]

lemma side_le (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    side m w ≤ 2 * Real.exp 8 * (1 + w * m) * J w ^ m := by
  have cont : Continuous fun q : (Fin m → T) × T =>
      Real.exp (-(w * (m - (e q.2 * total q.1).re))) := by fun_prop
  calc side m w ≤ ∫ y : Fin m → T, 2 * Real.exp 8 * (1 + w * m) *
        ∫ s : T, Real.exp (-(w * (m - (e s * total y).re))) := by
        apply integral_mono
        · exact integrable_of_continuous (by fun_prop)
        · exact ((integrable_of_continuous (μ := volume.prod volume) cont).integral_prod_left).const_mul _
        · intro y
          exact modulus_average hw _ _ (total_norm_le y)
    _ = 2 * Real.exp 8 * (1 + w * m) *
        ∫ s : T, ∫ y : Fin m → T, Real.exp (-(w * (m - (e s * total y).re))) := by
        rw [integral_const_mul, integral_integral_swap]
        exact integrable_of_continuous cont
    _ = _ := by
        congr 1
        have : ∀ s : T, ∫ y : Fin m → T, Real.exp (-(w * (m - (e s * total y).re))) = J w ^ m := by
          intro s
          rw [← flat_side, ← integral_add_right_eq_self (μ := (volume : Measure (Fin m → T)))
            (fun y => Real.exp (-(w * (m - (total y).re)))) (fun _ => s)]
          congr 1; funext y
          rw [← total_shift]; rfl
        rw [integral_congr_ae (Filter.Eventually.of_forall this)]
        simp

/-- The column integral for fixed row phases. -/
def Psi {M : ℕ} (p : ℝ) (y : Fin M → T) : ℝ := ∫ u : T, ∏ i, K p (y i + u)

@[fun_prop] lemma continuous_Psi {M : ℕ} (p : ℝ) : Continuous (Psi (M := M) p) := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure T))
    (f := fun (y : Fin M → T) (u : T) => ∏ i, K p (y i + u)) (s := Set.univ)
    (by simp only [Function.uncurry_def]; fun_prop) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma Psi_nonneg {M : ℕ} (p : ℝ) (y : Fin M → T) : 0 ≤ Psi p y :=
  integral_nonneg fun _ => prod_nonneg fun _ _ => K_nonneg _ _

lemma Psi_pow_le {M n : ℕ} {p : ℝ} (y : Fin M → T) :
    Psi p y ^ n ≤ ∫ u : Fin n → T,
      Real.exp (-(p * (1 - p) * (M * n - (total y * total u).re))) := by
  have h1 : Psi p y ≤ ∫ u : T, Real.exp (-(p * (1 - p) * (M - (total y * e u).re))) := by
    apply integral_mono (integrable_of_continuous (by fun_prop))
      (integrable_of_continuous (by fun_prop))
    intro u
    calc ∏ i, K p (y i + u) ≤ ∏ i, Real.exp (-(p * (1 - p) * (1 - (e (y i + u)).re))) :=
          prod_le_prod₀ (fun _ _ => K_nonneg _ _) fun _ _ => K_le _ _
      _ = _ := by
          rw [← Real.exp_sum]
          congr 1
          simp [total, sum_neg_distrib, ← mul_sum, e_add, sum_mul]
  refine (pow_le_pow_left₀ (Psi_nonneg p y) h1 n).trans (le_of_eq ?_)
  have := integral_fintype_prod_volume_eq_pow (𝕜 := ℝ) (ι := Fin n)
    (fun u : T => Real.exp (-(p * (1 - p) * (M - (total y * e u).re))))
  rw [Fintype.card_fin] at this
  rw [← this]
  congr 1; funext u
  rw [← Real.exp_sum]
  congr 1
  rw [sum_neg_distrib, ← mul_sum, sum_sub_distrib, ← Complex.re_sum, ← mul_sum]
  simp [total, mul_comm]

lemma separate {θ v M n a b : ℝ} (hθ : 0 ≤ θ) (hv : 0 ≤ v) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (haM : a ≤ M) (hbn : b ≤ n) :
    Real.exp (-(v * (M * n - a * b))) ≤
      Real.exp (-((1 - θ) * v * n * (M - a))) * Real.exp (-((1 - θ) * v * M * (n - b))) +
        Real.exp (-(θ * v * M * n)) := by
  by_cases h : M - a ≤ θ * M
  · rw [← Real.exp_add]
    have : Real.exp (-(v * (M * n - a * b))) ≤
        Real.exp (-((1 - θ) * v * n * (M - a)) + -((1 - θ) * v * M * (n - b))) := by
      apply Real.exp_le_exp.2
      have h1 : 0 ≤ (θ * M - (M - a)) * (n - b) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ θ * n * (M - a) := by
        have := sub_nonneg.2 haM; positivity
      nlinarith [mul_nonneg hv h1, mul_nonneg hv h2]
    linarith [Real.exp_pos (-(θ * v * M * n))]
  · push Not at h
    have : Real.exp (-(v * (M * n - a * b))) ≤ Real.exp (-(θ * v * M * n)) := by
      apply Real.exp_le_exp.2
      have h1 : 0 ≤ a * (n - b) := mul_nonneg ha (by linarith)
      have h2 : 0 ≤ n * ((M - a) - θ * M) := mul_nonneg hn (by linarith)
      nlinarith [mul_nonneg hv h1, mul_nonneg hv h2]
    have : 0 < Real.exp (-((1 - θ) * v * n * (M - a))) * Real.exp (-((1 - θ) * v * M * (n - b))) := by
      positivity
    linarith

/-- The integral of the column powers splits into two sides. -/
theorem integral_split {M n : ℕ} {p θ : ℝ} (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ y : Fin M → T, Psi p y ^ n ≤
      side M ((1 - θ) * (p * (1 - p)) * n) * side n ((1 - θ) * (p * (1 - p)) * M) +
        Real.exp (-(θ * (p * (1 - p)) * M * n)) := by
  have hv : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith)
  have pt : ∀ y : Fin M → T, Psi p y ^ n ≤
      Real.exp (-((1 - θ) * (p * (1 - p)) * n * (M - ‖total y‖))) *
        side n ((1 - θ) * (p * (1 - p)) * M) + Real.exp (-(θ * (p * (1 - p)) * M * n)) := by
    intro y
    refine (Psi_pow_le y).trans ?_
    calc _ ≤ ∫ u : Fin n → T,
          (Real.exp (-((1 - θ) * (p * (1 - p)) * n * (M - ‖total y‖))) *
            Real.exp (-((1 - θ) * (p * (1 - p)) * M * (n - ‖total u‖))) +
          Real.exp (-(θ * (p * (1 - p)) * M * n))) := by
          apply integral_mono (integrable_of_continuous (by fun_prop))
            (integrable_of_continuous (by fun_prop))
          intro u
          refine le_trans ?_ (separate hθ hv (Nat.cast_nonneg n)
            (norm_nonneg (total y)) (total_norm_le y) (total_norm_le u))
          apply Real.exp_le_exp.2
          have := (Complex.re_le_norm (total y * total u))
          rw [norm_mul] at this
          nlinarith [mul_le_mul_of_nonneg_left this hv]
      _ = _ := by
          rw [integral_add (integrable_of_continuous (by fun_prop)) (by simp), integral_const_mul]
          simp [side]
  calc _ ≤ ∫ y : Fin M → T, (Real.exp (-((1 - θ) * (p * (1 - p)) * n * (M - ‖total y‖))) *
        side n ((1 - θ) * (p * (1 - p)) * M) + Real.exp (-(θ * (p * (1 - p)) * M * n))) :=
        integral_mono (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop)) pt
    _ = _ := by
        rw [integral_add (integrable_of_continuous (by fun_prop)) (by simp), integral_mul_const]
        simp [side]

end MarginCost
