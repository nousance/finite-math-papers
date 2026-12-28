module

public import FiniteMath.FiniteLaw.JSSExtremizerAffine
public import FiniteMath.FiniteLaw.JSSMassMoments

@[expose] public section

/-!
# A strict moment loss for forms using two coordinates

The gap is independent of the number of free coordinates. Expose all but
two coordinates, average an affine permutation in one, and use uniqueness
of its law-preserving translation in the other. A separate AM-GM lemma
transfers one moment loss to a product loss without fractional powers.
-/

noncomputable section
namespace JSS.Extremizer
open Finset

theorem product_gap {P X : Type} [Fintype P] [Fintype X] {d : ℕ}
    (hd : 0 < d) (hc : Fintype.card P = d)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (f : P → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (i₀ : P) {C η : ℝ}
    (hm : ∀ i, (∑ x, p x * f i x ^ d) ≤ C)
    (hbad : (∑ x, p x * f i₀ x ^ d) ≤ C - η) :
    (∑ x, p x * ∏ i, f i x) ≤ C - η / d := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : (∑ i, ∑ x, p x * f i x ^ d) ≤ (d : ℝ) * C - η := by
    calc
      _ ≤ ∑ i, (C - if i = i₀ then η else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i = i₀
        · simpa [hi] using hbad
        · simpa [hi] using hm i
      _ = _ := by simp [sum_sub_distrib, hc]
  have hprod : (d : ℝ) * (∑ x, p x * ∏ i, f i x) ≤ (d : ℝ) * C - η := by
    calc
      _ = ∑ x, p x * ((d : ℝ) * ∏ i, f i x) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => mul_left_comm _ _ _
      _ ≤ ∑ x, p x * ∑ i, f i x ^ d :=
        sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (JSS.sparse_amgm hd hc (fun i => f i x) (fun i => hf i x)) (hp x))
      _ = ∑ i, ∑ x, p x * f i x ^ d := by simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ _ := hsum
  apply (mul_le_mul_iff_right₀ hd').mp
  have he : (d : ℝ) * (C - η / d) = (d : ℝ) * C - η := by
    field_simp
  rw [he]
  exact hprod

section PrimeField
variable {q : ℕ} [Fact q.Prime]

theorem two_affine_mixture_gap (μ : ZMod q → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, μ x ≠ μ y) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hmax : ∀ x, μ x ≤ ρ) (hδ : 0 ≤ δ)
    {j : ℕ} (a : (ZMod q)ˣ) (b c : ZMod q) (hb : b ≠ 0)
    (hgap : ∀ (u : (ZMod q)ˣ) (v : ZMod q), ¬ Preserves μ (affine u v) →
      (∑ x, μ x * μ ((u : ZMod q) * x + v) ^ j) ≤ collision μ j - δ) :
    (∑ y, μ y * ∑ x, μ x * μ ((a : ZMod q) * x + (b * y + c)) ^ j) ≤
      collision μ j - (1 - ρ) * δ := by
  classical
  let good (y : ZMod q) := Preserves μ (affine a (b * y + c))
  apply mixture_gap μ _ hμ hs good hδ
  · intro y
    split
    · exact permutation_moment_le μ hμ (affine a (b * y + c)) j
    · exact hgap a (b * y + c) ‹¬ good y›
  · apply unique_mass_le μ hρ hmax good
    intro y z hy hz
    have he := affine_translation_unique μ hn a hy hz
    exact mul_left_cancel₀ hb (add_right_cancel he)

variable {F : Type} [Fintype F] [DecidableEq F]

def formMoment (μ : ZMod q → ℝ)
    (L : (F → ZMod q) →ₗ[ZMod q] ZMod q) (j : ℕ) : ℝ :=
  ∑ x : F → ZMod q, JSS.maskMass μ x * μ (L x) ^ j

omit [Fintype F] in
theorem form_update (L : (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (x : F → ZMod q) (i : F) (z : ZMod q) :
    L (Function.update x i z) = L x + L (Pi.single i 1) * (z - x i) := by
  have he : Function.update x i z = x + (z - x i) • (Pi.single i 1 : F → ZMod q) := by
    funext a
    by_cases ha : a = i
    · subst a
      simp
    · simp [ha]
  rw [he, map_add, map_smul, smul_eq_mul, mul_comm]

/-- Two nonzero coordinate coefficients force a uniform loss, regardless
of the other coefficients and of the total number of coordinates. -/
theorem two_coordinate_moment_gap (μ : ZMod q → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, μ x ≠ μ y) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hmax : ∀ x, μ x ≤ ρ) (hδ : 0 ≤ δ)
    {j : ℕ} (L : (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (i l : F) (hil : i ≠ l)
    (hi : L (Pi.single i 1) ≠ 0) (hl : L (Pi.single l 1) ≠ 0)
    (hgap : ∀ (u : (ZMod q)ˣ) (v : ZMod q), ¬ Preserves μ (affine u v) →
      (∑ x, μ x * μ ((u : ZMod q) * x + v) ^ j) ≤ collision μ j - δ) :
    formMoment μ L j ≤ collision μ j - (1 - ρ) * δ := by
  let a : (ZMod q)ˣ := Units.mk0 (L (Pi.single i 1)) hi
  let b := L (Pi.single l 1)
  let c (x : F → ZMod q) := L x - L (Pi.single i 1) * x i - b * x l
  have he (x : F → ZMod q) (y z : ZMod q) :
      L (Function.update (Function.update x l y) i z) = (a : ZMod q) * z + (b * y + c x) := by
    rw [form_update, form_update, Function.update_of_ne hil]
    simp only [a, b, c, Units.val_mk0]
    ring
  unfold formMoment
  rw [JSS.sparse_resample hs i (fun x => μ (L x) ^ j)]
  rw [JSS.sparse_resample hs l
    (fun x => ∑ z, μ z * μ (L (Function.update x i z)) ^ j)]
  simp_rw [he]
  calc
    _ ≤ ∑ x : F → ZMod q, JSS.maskMass μ x * (collision μ j - (1 - ρ) * δ) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (JSS.maskMass_nonneg hμ x)
      exact two_affine_mixture_gap μ hμ hs hn hρ hmax hδ a b (c x) hl hgap
    _ = _ := by rw [← sum_mul, JSS.maskMass_sum hs, one_mul]

/-- Homogeneous linear forms are determined by their coordinate coefficients. -/
theorem form_eq_sum (L : (F → ZMod q) →ₗ[ZMod q] ZMod q) (x : F → ZMod q) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  calc
    L x = ∑ i, L (Pi.single i (x i)) := by rw [← map_sum, univ_sum_single]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have he : Pi.single i (x i) = (x i) • (Pi.single i 1 : F → ZMod q) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [he, map_smul, smul_eq_mul, mul_comm]

theorem exists_nonzero_coefficient (L : (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (hL : L ≠ 0) : ∃ i, L (Pi.single i 1) ≠ 0 := by
  by_contra! h
  apply hL
  apply LinearMap.ext
  intro x
  change L x = 0
  rw [form_eq_sum]
  simp [h]

theorem form_single_coordinate (L : (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (i : F) (hzero : ∀ l, l ≠ i → L (Pi.single l 1) = 0) :
    ∀ x, L x = L (Pi.single i 1) * x i := by
  intro x
  rw [form_eq_sum]
  apply sum_eq_single i
  · intro l _ hli
    rw [hzero l hli, zero_mul]
  · simp

theorem single_coordinate_moment (μ : ZMod q → ℝ) (hs : ∑ x, μ x = 1)
    (L : (F → ZMod q) →ₗ[ZMod q] ZMod q) (i : F) (a : (ZMod q)ˣ)
    (hL : ∀ x, L x = (a : ZMod q) * x i) (j : ℕ) :
    formMoment μ L j = permutationMoment μ (affine a 0) j := by
  unfold formMoment
  rw [JSS.sparse_resample hs i (fun x => μ (L x) ^ j)]
  simp_rw [hL, Function.update_self]
  rw [← sum_mul, JSS.maskMass_sum hs, one_mul]
  simp [permutationMoment]

theorem nonzero_form_moment_le (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) (L : (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (hL : L ≠ 0) (j : ℕ) : formMoment μ L j ≤ collision μ j := by
  obtain ⟨i, hi⟩ := exists_nonzero_coefficient L hL
  let a : (ZMod q)ˣ := Units.mk0 (L (Pi.single i 1)) hi
  have he (x : F → ZMod q) (z : ZMod q) :
      L (Function.update x i z) = (a : ZMod q) * z + (L x - (a : ZMod q) * x i) := by
    rw [form_update]
    simp only [a, Units.val_mk0]
    ring
  unfold formMoment
  rw [JSS.sparse_resample hs i (fun x => μ (L x) ^ j)]
  simp_rw [he]
  calc
    _ ≤ ∑ x : F → ZMod q, JSS.maskMass μ x * collision μ j := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (JSS.maskMass_nonneg hμ x)
      exact permutation_moment_le μ hμ (affine a (L x - (a : ZMod q) * x i)) j
    _ = _ := by rw [← sum_mul, JSS.maskMass_sum hs, one_mul]

/-- A single free coordinate, copied with a law-preserving multiplier. -/
def IsCopy (μ : ZMod q → ℝ) (L : (F → ZMod q) →ₗ[ZMod q] ZMod q) : Prop :=
  ∃ (i : F) (a : (ZMod q)ˣ), Preserves μ (affine a 0) ∧ ∀ x, L x = (a : ZMod q) * x i

/-- Finite affine inspection yields a positive loss for every nonzero
form that is not one law-preserving coordinate copy. The same η works in
every finite dimension m. -/
theorem noncopy_uniform_gap (μ : ZMod q → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, μ x ≠ μ y) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hmax : ∀ x, μ x ≤ ρ)
    {j : ℕ} (hj : 0 < j) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F : Type) [Fintype F] [DecidableEq F]
      (L : (F → ZMod q) →ₗ[ZMod q] ZMod q),
      L ≠ 0 → ¬ IsCopy μ L → formMoment μ L j ≤ collision μ j - η := by
  obtain ⟨δ, hδ, hgap⟩ := affine_gap μ hμ hj
  refine ⟨(1 - ρ) * δ, mul_pos (sub_pos.mpr hρ1) hδ, ?_⟩
  intro F _ _ L hL hcopy
  obtain ⟨i, hi⟩ := exists_nonzero_coefficient L hL
  by_cases ht : ∃ l, l ≠ i ∧ L (Pi.single l 1) ≠ 0
  · obtain ⟨l, hli, hl⟩ := ht
    exact two_coordinate_moment_gap μ hμ hs hn hρ hmax hδ.le L i l hli.symm hi hl hgap
  · have hz : ∀ l, l ≠ i → L (Pi.single l 1) = 0 := by simpa using ht
    let a : (ZMod q)ˣ := Units.mk0 (L (Pi.single i 1)) hi
    have he : ∀ x, L x = (a : ZMod q) * x i := form_single_coordinate L i hz
    have hbad : ¬ Preserves μ (affine a 0) := fun h => hcopy ⟨i, a, h, he⟩
    rw [single_coordinate_moment μ hs L i a he j]
    have hb := hgap a 0 hbad
    change permutationMoment μ (affine a 0) j ≤ collision μ j - δ at hb
    have hfee : (1 - ρ) * δ ≤ δ := by nlinarith
    linarith

end PrimeField
end JSS.Extremizer
