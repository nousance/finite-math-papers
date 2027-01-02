module

public import Review.BallsCellsProof.Final
public import Review.BallsCellsProof.Extra
public import Review.BallsNormalProof.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # The Gaussian law on the slice in orthonormal coordinates -/

noncomputable section
namespace BallsSlice
open Finset MeasureTheory
open BallsCell (slice gaussian)
open BallsNormal (gauss bell gauss_density)
open scoped Classical ENNReal InnerProductSpace

variable {ι G R T : Type} [Fintype ι] [Fintype G] [Fintype R]

theorem slice_gauss {n : ℝ} {M : ι → ℝ} (hn : 0 < n) (hM : ∀ i, 0 < M i) (kd : ι → G) (A : R → ι → ℤ) (c z : T → ι → ℝ)
    (hz : ∀ a, (fun i => M i / n * z a i) ∈ slice kd A) (hc : ∀ a, ∀ w ∈ slice kd A, ∑ i, c a i * w i = ∑ i, z a i * w i) :
    ∃ (f : ℕ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)), Function.Injective e ∧ Set.range e = slice kd A ∧ ∃ v : T → Fin f → ℝ,
      (∀ a b, ∑ k, v a k * v b k = ∑ i, M i / n * (z a i * z b i)) ∧ (∀ a ξ, ∑ i, c a i * e ξ i = ∑ k, v a k * ξ k) ∧
      ∀ E : (ι → ℝ) → Prop, MeasurableSet {w | E w} → gaussian n M e E = (gauss (Fin f)).real {ξ | E (e ξ)} := by
  set l : ι → ℝ := fun i => M i / n with hl
  have l0 : ∀ i, 0 < l i := fun i => div_pos (hM i) hn
  have s0 : ∀ i, 0 < Real.sqrt (l i) := fun i => Real.sqrt_pos.2 (l0 i)
  have ss : ∀ i, Real.sqrt (l i) * Real.sqrt (l i) = l i := fun i => Real.mul_self_sqrt (l0 i).le
  let V : Submodule ℝ (EuclideanSpace ℝ ι) :=
    { carrier := {x | (fun i => Real.sqrt (l i) * x i) ∈ slice kd A}
      add_mem' := by
        rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨fun g => ?_, fun r => ?_⟩
        · simp only [PiLp.add_apply, mul_add, sum_add_distrib, h1, h3, add_zero]
        · simp only [PiLp.add_apply, mul_add, sum_add_distrib, h2, h4, add_zero]
      zero_mem' := ⟨fun g => by simp, fun r => by simp⟩
      smul_mem' := by
        rintro c u ⟨h1, h2⟩
        refine ⟨fun g => ?_, fun r => ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, h1, mul_zero]
        · simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, h2, mul_zero] }
  let b := stdOrthonormalBasis ℝ V
  let f := Module.finrank ℝ V
  let sc : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => Real.sqrt (l i) * x i
      map_add' := fun x y => by funext i; simp [mul_add]
      map_smul' := fun c x => by funext i; simp [mul_left_comm] }
  let e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ) := sc ∘ₗ V.subtype ∘ₗ b.toBasis.equivFun.symm.toLinearMap
  have he : ∀ u i, e u i = Real.sqrt (l i) * ((b.toBasis.equivFun.symm u : V) : EuclideanSpace ℝ ι) i := fun u i => rfl
  have eV : ∀ u, ((b.toBasis.equivFun.symm u : V)) = ∑ k, u k • b k := fun u => by
    rw [Module.Basis.equivFun_symm_apply]; simp
  let ζ : T → V := fun a => ⟨WithLp.toLp 2 fun i => Real.sqrt (l i) * z a i, by
    have := hz a
    change (fun i => Real.sqrt (l i) * (Real.sqrt (l i) * z a i)) ∈ slice kd A
    simp only [← mul_assoc, ss]; exact this⟩
  have inV : ∀ x y : V, ⟪x, y⟫_ℝ = ∑ i, (x : EuclideanSpace ℝ ι) i * (y : EuclideanSpace ℝ ι) i := fun x y => by
    rw [Submodule.coe_inner, PiLp.inner_apply]; exact sum_congr rfl fun i _ => by simp [mul_comm]
  have sq_e : ∀ u, ∑ i, e u i ^ 2 / (2 * l i) = (∑ k, u k ^ 2) / 2 := by
    intro u
    have h1 : ⟪(b.toBasis.equivFun.symm u : V), (b.toBasis.equivFun.symm u : V)⟫_ℝ = ∑ k, u k ^ 2 := by
      rw [eV, b.orthonormal.inner_sum]; exact sum_congr rfl fun k _ => by simp [sq]
    rw [← h1, inV, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [he, mul_pow, sq (Real.sqrt (l i)), ss]
    have := (l0 i).ne'
    field_simp
  refine ⟨f, e, ?_, ?_, fun a k => ⟪ζ a, b k⟫_ℝ, fun a a' => ?_, fun a ξ => ?_, fun E hE => ?_⟩
  · intro u u' h
    apply b.toBasis.equivFun.symm.injective
    refine Subtype.ext ?_
    ext i
    have := congrFun h i
    rw [he, he] at this
    exact mul_left_cancel₀ (s0 i).ne' this
  · ext w; constructor
    · rintro ⟨u, rfl⟩
      exact (b.toBasis.equivFun.symm u).2
    · intro hw
      let x : V := ⟨WithLp.toLp 2 fun i => w i / Real.sqrt (l i), by
        change (fun i => Real.sqrt (l i) * (w i / Real.sqrt (l i))) ∈ slice kd A
        have : (fun i => Real.sqrt (l i) * (w i / Real.sqrt (l i))) = w := by
          funext i; have := (s0 i).ne'; field_simp
        rw [this]; exact hw⟩
      refine ⟨b.toBasis.equivFun x, ?_⟩
      funext i
      rw [he, LinearEquiv.symm_apply_apply]
      change Real.sqrt (l i) * (w i / Real.sqrt (l i)) = w i
      have := (s0 i).ne'; field_simp
  · have := b.sum_inner_mul_inner (ζ a) (ζ a')
    have h2 : ∀ k, ⟪ζ a', b k⟫_ℝ = ⟪b k, ζ a'⟫_ℝ := fun k => real_inner_comm _ _
    simp only [h2]
    rw [this, inV]
    refine sum_congr rfl fun i _ => ?_
    change Real.sqrt (l i) * z a i * (Real.sqrt (l i) * z a' i) = l i * _
    rw [show Real.sqrt (l i) * z a i * (Real.sqrt (l i) * z a' i) = (Real.sqrt (l i) * Real.sqrt (l i)) * (z a i * z a' i) by ring, ss]
  · rw [hc a (e ξ) (b.toBasis.equivFun.symm ξ).2]
    have h1 : ∑ k, ⟪ζ a, b k⟫_ℝ * ξ k = ⟪ζ a, (b.toBasis.equivFun.symm ξ : V)⟫_ℝ := by
      rw [eV, inner_sum]; exact sum_congr rfl fun k _ => by rw [mul_comm]; exact (real_inner_smul_right (ζ a) (b k) (ξ k)).symm
    rw [h1, inV]
    refine sum_congr rfl fun i _ => ?_
    change z a i * e ξ i = Real.sqrt (l i) * z a i * _
    rw [he]; ring
  · obtain ⟨κ, k0, k1, hκ⟩ := gauss_density (F := Fin f)
    have ce : Measurable e := (LinearMap.continuous_of_finiteDimensional e).measurable
    have m1 : MeasurableSet {ξ | E (e ξ)} := ce hE
    unfold gaussian
    have ib : ∀ u, Real.exp (-∑ i, e u i ^ 2 / (2 * (M i / n))) = bell u := fun u => by
      unfold bell; rw [neg_div, ← sq_e u]
    simp only [ib]
    have h1 := hκ _ m1
    have h2 := hκ Set.univ MeasurableSet.univ
    rw [measure_univ, Measure.restrict_univ] at h2
    have k2 : κ.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨k0, k1⟩
    have h3 : κ.toReal * (∫⁻ u : Fin f → ℝ, ENNReal.ofReal (bell u) : ℝ≥0∞).toReal = 1 := by rw [← ENNReal.toReal_mul, ← h2]; simp
    unfold Measure.real
    rw [h1, ENNReal.toReal_mul, div_eq_iff (right_ne_zero_of_mul (h3 ▸ one_ne_zero)), mul_comm κ.toReal, mul_assoc, h3, mul_one]

end BallsSlice
