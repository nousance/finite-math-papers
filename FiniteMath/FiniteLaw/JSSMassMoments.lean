module

public import FiniteMath.FiniteLaw.JSSMassMeans
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# The kth moment of the mass at a required symbol

A homogeneous form is identically zero or injective in one input coordinate
when the others are fixed. In the second case we expose that coordinate by
an exchange of two independent letters.
-/

namespace JSS
open Finset
noncomputable section

variable {ι : Type} {J : Type} [Fintype J]

/-- Product-law mass before encoding letters into the field. -/
def maskMass (w : ι → ℝ) (x : J → ι) : ℝ := ∏ j, w (x j)

theorem maskMass_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : J → ι) :
    0 ≤ maskMass w x := prod_nonneg fun j _ => hw (x j)

variable [Fintype ι] [DecidableEq J]

theorem maskMass_sum {w : ι → ℝ} (hs : ∑ i, w i = 1) :
    (∑ x : J → ι, maskMass w x) = 1 := by
  have h := prod_univ_sum (fun _ : J => (univ : Finset ι)) (fun _ i => w i)
  simpa [maskMass, hs, Fintype.piFinset_univ] using h.symm

private def swapLetter (j : J) : ((J → ι) × ι) ≃ ((J → ι) × ι) where
  toFun z := (Function.update z.1 j z.2, z.1 j)
  invFun z := (Function.update z.1 j z.2, z.1 j)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

omit [Fintype ι] in
private theorem swapLetter_mass (j : J) (w : ι → ℝ) (x : J → ι) (i : ι) :
    maskMass w x * w i = maskMass w (Function.update x j i) * w (x j) := by
  unfold maskMass
  rw [← mul_prod_erase univ (fun t => w (x t)) (mem_univ j),
    ← mul_prod_erase univ (fun t => w (Function.update x j i t)) (mem_univ j)]
  have h : (∏ t ∈ univ.erase j, w (Function.update x j i t)) =
      ∏ t ∈ univ.erase j, w (x t) := by
    apply prod_congr rfl
    intro t ht
    rw [Function.update_of_ne (mem_erase.mp ht).1]
  rw [h, Function.update_self]
  ac_rfl

/-- Replacing one random letter by an independent letter preserves the law. -/
theorem sparse_resample {w : ι → ℝ} (hs : ∑ i, w i = 1) (j : J)
    (f : (J → ι) → ℝ) :
    (∑ x, maskMass w x * f x) =
      ∑ x, maskMass w x * ∑ i, w i * f (Function.update x j i) := by
  let F : (J → ι) × ι → ℝ := fun z => maskMass w z.1 * w z.2 * f z.1
  have h := (swapLetter j).sum_comp F
  have he (x : J → ι) (i : ι) :
      F (swapLetter j (x,i)) = maskMass w x * (w i * f (Function.update x j i)) := by
    change maskMass w (Function.update x j i) * w (x j) * _ = _
    rw [← swapLetter_mass, mul_assoc]
    rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [he, ← mul_sum] at h
  rw [h]
  apply sum_congr rfl
  intro x _
  simp [F, ← sum_mul, ← mul_sum, hs]

variable {q k : ℕ} [Fact q.Prime] {w : ι → ℝ} {a : ι → ZMod q}

/-- Extend the alphabet mass by zero to every other residue. -/
def symbolMass (w : ι → ℝ) (a : ι → ZMod q) (z : ZMod q) : ℝ :=
  ∑ i, if a i = z then w i else 0

omit [Fact q.Prime] in
theorem symbolMass_nonneg (hw : ∀ i, 0 ≤ w i) (z : ZMod q) :
    0 ≤ symbolMass w a z :=
  sum_nonneg fun i _ => by split <;> simp [hw]

omit [Fact q.Prime] in
theorem symbolMass_letter (ha : Function.Injective a) (w : ι → ℝ) (i : ι) :
    symbolMass w a (a i) = w i := by
  unfold symbolMass
  rw [sum_eq_single i]
  · simp
  · exact fun j _ hj => ite_eq_right (fun e => hj (ha e))
  · simp

theorem symbolMass_power_sum (ha : Function.Injective a) (w : ι → ℝ) (k : ℕ) :
    (∑ z, symbolMass w a z ^ (k+1)) = ∑ i, w i ^ (k+1) := by
  calc
    _ = ∑ z, ∑ i, if a i = z then symbolMass w a z ^ k * w i else 0 := by
      apply sum_congr rfl
      intro z _
      rw [pow_succ]
      conv_lhs => rhs; unfold symbolMass
      simp_rw [mul_sum, mul_ite, mul_zero]
    _ = _ := by
      rw [sum_comm]
      simp [symbolMass_letter ha, pow_succ]

/-- Young's inequality and injectivity bound the moment along any
injective image of the alphabet, including every nonconstant affine image. -/
theorem sparse_injective_moment (hw : ∀ i, 0 ≤ w i) (ha : Function.Injective a)
    (k : ℕ) {b : ι → ZMod q} (hb : Function.Injective b) :
    (∑ i, w i * symbolMass w a (b i) ^ k) ≤ ∑ i, w i ^ (k+1) := by
  have hinj : (∑ i, symbolMass w a (b i) ^ (k+1)) ≤ ∑ i, w i ^ (k+1) := by
    rw [← symbolMass_power_sum ha w k,
      ← sum_image (f := fun z => symbolMass w a z ^ (k+1)) (s := univ) hb.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      pow_nonneg (symbolMass_nonneg hw _) _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k + 1 by positivity)
  calc
    _ ≤ ∑ i, (w i ^ (k+1) + k * symbolMass w a (b i) ^ (k+1)) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => sparse_young k (hw i) (symbolMass_nonneg hw _)
    _ = (∑ i, w i ^ (k+1)) + k * ∑ i, symbolMass w a (b i) ^ (k+1) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ (∑ i, w i ^ (k+1)) + k * ∑ i, w i ^ (k+1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hinj (Nat.cast_nonneg _)) _
    _ = _ := by rw [add_mul, one_mul, add_comm]

omit [Fintype ι] [Fintype J] in
private theorem sparse_form_update_injective (ha : Function.Injective a)
    (L : (J → ZMod q) →ₗ[ZMod q] ZMod q) (j : J)
    (hj : L (Pi.single j 1) ≠ 0) (x : J → ι) :
    Function.Injective (fun i => L (a ∘ Function.update x j i)) := by
  intro u v h
  have he : a ∘ Function.update x j u - a ∘ Function.update x j v =
      (a u - a v) • (Pi.single j 1 : J → ZMod q) := by
    funext l
    by_cases hl : l = j
    · subst l
      simp
    · simp [hl]
  dsimp only at h
  have hz := congrArg L he
  rw [map_sub, map_smul, smul_eq_mul, h, sub_self] at hz
  exact ha (sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hj))

/-- Moment bound for a homogeneous pivot form, including the zero form. -/
theorem sparse_form_moment (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) {β : ℝ}
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if a i = 0 then w i else 0) ≤ β)
    (L : (J → ZMod q) →ₗ[ZMod q] ZMod q) :
    (∑ x : J → ι, maskMass w x * symbolMass w a (L (a ∘ x)) ^ k) ≤ β ^ k := by
  by_cases h : ∃ j, L (Pi.single j 1) ≠ 0
  · obtain ⟨j, hj⟩ := h
    rw [sparse_resample hs j (fun x => symbolMass w a (L (a ∘ x)) ^ k)]
    calc
      _ ≤ ∑ x : J → ι, maskMass w x * β ^ k := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (maskMass_nonneg hw x)
        exact (sparse_injective_moment hw ha k
          (sparse_form_update_injective ha L j hj x)).trans hm
      _ = _ := by rw [← sum_mul, maskMass_sum hs, one_mul]
  · push Not at h
    have hzero (x : J → ZMod q) : L x = 0 := by
      rw [← univ_sum_single x, map_sum]
      apply sum_eq_zero
      intro j _
      have hs' : Pi.single j (x j) = (x j) • (Pi.single j 1 : J → ZMod q) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hs', map_smul, h, smul_zero]
    simp_rw [hzero, ← sum_mul, maskMass_sum hs, one_mul]
    exact pow_le_pow_left₀ (symbolMass_nonneg hw _) hz k

end
end JSS
