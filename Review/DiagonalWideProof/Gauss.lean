module

public import Review.DiagonalWideProof.Limit
public import Review.DiagonalWideProof.Rotate
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # The limit law is a chi-square law -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset MeasureTheory Filter Topology
open scoped Classical

/-- The mean of ψ(|g|^2) for a standard Gaussian vector g with D₀ entries: ψ integrated against the chi-square law. -/
def chi (D0 : ℕ) (ψ : ℝ → ℝ) : ℝ := (√(2 * Real.pi) ^ D0)⁻¹ * ∫ g : Fin D0 → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2)

theorem gau_mass (ι : Type) [Fintype ι] : ∫ g : ι → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) = √(2 * Real.pi) ^ Fintype.card ι := by
  have e : ∀ g : ι → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) = ∏ i, Real.exp (-(1 / 2) * g i ^ 2) := fun g => by
    rw [← Real.exp_sum, ← mul_sum]; congr 1; ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_pow fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2), integral_gaussian]
  congr 2; ring

theorem split_int {D0 r : ℕ} (ψ : ℝ → ℝ) :
    ∫ g : Fin D0 ⊕ Fin r → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g (Sum.inl i) ^ 2) =
      √(2 * Real.pi) ^ (D0 + r) * chi D0 ψ := by
  have p := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin D0 ⊕ Fin r => ℝ)
  have h := p.integral_comp' (g := fun q : (Fin D0 → ℝ) × (Fin r → ℝ) =>
    (Real.exp (-(1 / 2 * ∑ i, q.1 i ^ 2)) * ψ (∑ i, q.1 i ^ 2)) * Real.exp (-(1 / 2 * ∑ i, q.2 i ^ 2)))
  have e : ∀ g : Fin D0 ⊕ Fin r → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g (Sum.inl i) ^ 2) =
      (fun q : (Fin D0 → ℝ) × (Fin r → ℝ) => (Real.exp (-(1 / 2 * ∑ i, q.1 i ^ 2)) * ψ (∑ i, q.1 i ^ 2)) * Real.exp (-(1 / 2 * ∑ i, q.2 i ^ 2)))
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin D0 ⊕ Fin r => ℝ) g) := by
    intro g
    change _ = (Real.exp (-(1 / 2 * ∑ i, g (Sum.inl i) ^ 2)) * ψ (∑ i, g (Sum.inl i) ^ 2)) * Real.exp (-(1 / 2 * ∑ i, g (Sum.inr i) ^ 2))
    rw [Fintype.sum_sum_type, mul_add, neg_add, Real.exp_add]; ring
  rw [integral_congr_ae (Eventually.of_forall e), h, Measure.volume_eq_prod,
    integral_prod_mul (fun g : Fin D0 → ℝ => Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2)) (fun g : Fin r → ℝ => Real.exp (-(1 / 2 * ∑ i, g i ^ 2))), gau_mass, chi, Fintype.card_fin, pow_add]
  have : (√(2 * Real.pi) ^ D0 : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  field_simp

/-- A linear change of variables multiplies all integrals by the same positive constant. -/
theorem change {D : ℕ} {ι : Type} [Fintype ι] (L : (Fin D → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : ∃ c : ℝ, 0 < c ∧ ∀ F : (ι → ℝ) → ℝ, ∫ y, F (L y) = c * ∫ g, F g := by
  set T := L.toContinuousLinearEquiv with hT
  have hm : Measure.IsAddHaarMeasure (Measure.map T (volume : Measure (Fin D → ℝ))) := T.isAddHaarMeasure_map _
  set ν := Measure.map T (volume : Measure (Fin D → ℝ)) with hν
  have e := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure (ι → ℝ))
  have c0 : 0 < Measure.addHaarScalarFactor ν (volume : Measure (ι → ℝ)) := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨Measure.addHaarScalarFactor ν (volume : Measure (ι → ℝ)), by exact_mod_cast c0, fun F => ?_⟩
  have h1 : ∫ y, F (L y) = ∫ g, F g ∂ν := (integral_map_equiv T.toHomeomorph.toMeasurableEquiv F).symm
  rw [h1]
  conv_lhs => rw [e]
  rw [integral_smul_nnreal_measure]; rfl

variable {B : Type} [Fintype B] {D D0 : ℕ}

/-- The quotient of the Gaussian integrals over the lattice space. -/
theorem ratio [Nonempty B] {a : Fin D → B → ℤ} (inj : ∀ z, app a z = 0 → z = 0) (o : Fin D0 → B → ℝ)
    (orth : ∀ i j, ∑ x, o i x * o j x = if i = j then 1 else 0) (mem : ∀ i, ∃ y, appR a y = o i) :
    ∃ I : ℝ, 0 < I ∧ ∀ ψ : ℝ → ℝ, ∫ y : Fin D → ℝ, Real.exp (-(Fintype.card B / 2 * ∑ x, appR a y x ^ 2)) *
      ψ (Fintype.card B * ∑ i, (∑ x, o i x * appR a y x) ^ 2) = I * chi D0 ψ := by
  obtain ⟨r, L, h1, h2⟩ := coordinates inj o orth mem
  set N : ℝ := ((Fintype.card B : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have sN : √N ^ 2 = N := Real.sq_sqrt N0.le
  have sN0 : √N ≠ 0 := (Real.sqrt_pos.mpr N0).ne'
  obtain ⟨c, c0, hc⟩ := change (L.trans (LinearEquiv.smulOfNeZero ℝ _ (√N) sN0))
  refine ⟨c * √(2 * Real.pi) ^ (D0 + r), by have := Real.pi_pos; positivity, fun ψ => ?_⟩
  have := hc fun g => Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g (Sum.inl i) ^ 2)
  rw [split_int, ← mul_assoc] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : ∀ i, (L.trans (LinearEquiv.smulOfNeZero ℝ _ (√N) sN0)) y i = √N * L y i := fun i => rfl
  simp only [e, mul_pow, sN, h1, h2, ← mul_sum]
  congr 3; ring

/-- Convergence to the chi-square law: the weighted mean of a bounded continuous function of N Σ_i ⟨o_i, h/√n⟩^2. -/
theorem to_chi [Nonempty B] {a : Fin D → B → ℤ} (zero : ∀ z, ∑ x, app a z x = 0) (inj : ∀ z, app a z = 0 → z = 0) (o : Fin D0 → B → ℝ)
    (orth : ∀ i j, ∑ x, o i x * o j x = if i = j then 1 else 0) (mem : ∀ i, ∃ y, appR a y = o i) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {M : ℝ}
    (hM : ∀ t, |ψ t| ≤ M) :
    Tendsto (fun k : ℕ => (∑' z : Fin D → ℤ, Wt a (k + 1) z * ψ (Fintype.card B * ∑ i, (∑ x, o i x * (((app a z x : ℤ) : ℝ) / sq B (k + 1))) ^ 2)) /
      ∑' z : Fin D → ℤ, Wt a (k + 1) z) atTop (𝓝 (chi D0 ψ)) := by
  obtain ⟨I, I0, hI⟩ := ratio inj o orth mem
  have l1 := limit zero inj (φ := fun v => ψ (Fintype.card B * ∑ i, (∑ x, o i x * v x) ^ 2)) (by fun_prop) (M := M) fun v => hM _
  have l2 := limit zero inj (φ := fun v => 1) continuous_const (M := 1) fun v => by simp
  rw [hI] at l1
  have one := hI fun _ => 1
  have c1 : chi D0 (fun _ => 1) = 1 := by
    simp only [chi, mul_one]; rw [gau_mass, Fintype.card_fin]
    have : (√(2 * Real.pi) ^ D0 : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
    field_simp
  rw [c1, mul_one] at one
  rw [one] at l2
  have l := l1.div l2 I0.ne'
  rw [mul_div_cancel_left₀ _ I0.ne'] at l
  refine l.congr fun k => ?_
  have s0 : (sq B (k + 1) ^ D)⁻¹ ≠ 0 := by
    have : 0 < sq B (k + 1) := Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast Fintype.card_pos) (Nat.cast_pos.mpr k.succ_pos))
    positivity
  simp only [mul_one, Pi.div_apply]
  rw [mul_div_mul_left _ _ s0]

end DiagonalWide
