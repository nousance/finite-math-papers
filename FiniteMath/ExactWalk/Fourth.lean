module

public import FiniteMath.ExactWalk.ExchangeScalar
public import FiniteMath.ExactWalk.FourthChar

@[expose] public section

/-!
# A fourth-power estimate on two binary bases

The two bases have a common set of coordinate vectors. Split its weight
equally in Cauchy–Schwarz. Each resulting sum has squared factors on the
common block and fourth powers elsewhere. Summing over the two signs
cancels each common factor, leaving a lazy kernel on every exchanged column.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {F R : Type} {p : ℝ}

private lemma single_factor_sq (hp : 0 ≤ p) (hle : p ≤ 1 / 32) {z : ℂ} (hz : ‖z‖ = 1)
    (χ : AddChar (F → Bit) ℂ) (v : F → Bit) :
    factor z (χ v) ^ 2 ≤ kernel p z ^ 2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul, ← pow_mul]
  have he := factor_fourth hp hle hz
  rcases fourth_sign χ v with h | h
  · rw [h]
    exact (le_add_of_nonneg_right (by positivity)).trans he
  · rw [h]
    exact (le_add_of_nonneg_left (by positivity)).trans he

variable [Fintype F]

private lemma fourth_energy (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    {D : Finset F} {J : Finset R} {d : R → F → Bit} (h : fourthSpans D J d)
    {z : F → ℂ} {w : R → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ j, ‖w j‖ = 1) :
    (∑ χ : AddChar (F → Bit) ℂ,
      ((∏ i ∈ D, factor (z i) (χ (Pi.single i 1))) *
        ∏ j ∈ J, factor (w j) (χ (d j)) ^ 2) ^ 2) ≤
      (∏ j ∈ J, kernel p (w j)) ^ 4 := by
  have he := fourth_product h (fun i b => factor (z i) b ^ 2) (fun j b => factor (w j) b ^ 4)
    (fun _ _ => sq_nonneg _) (fun _ _ => by positivity)
  simp only [factor_pair (hz _), prod_const_one, one_mul] at he
  simp only [mul_pow, ← prod_pow, ← pow_mul]
  exact he.trans (prod_le_prod₀ (fun _ _ => by positivity) fun j _ => factor_fourth hp hle (hw j))

variable [Fintype R]

/-- The displaced coordinates are chosen using the binary columns alone. The
estimate then holds simultaneously for all phases on the two blocks. -/
theorem fourth_bound (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (d : R → F → Bit) :
    ∃ U : Finset F, U.card = Module.finrank Bit (Submodule.span Bit (Set.range d)) ∧
      ∀ (z : F → ℂ) (w : R → ℂ), (∀ i, ‖z i‖ = 1) → (∀ j, ‖w j‖ = 1) →
        (∑ χ : AddChar (F → Bit) ℂ,
          (∏ i, factor (z i) (χ (Pi.single i 1)) ^ 2) * ∏ j, factor (w j) (χ (d j)) ^ 2) ≤
          ((∏ i ∈ U, kernel p (z i)) * ∏ j, kernel p (w j)) ^ 2 := by
  obtain ⟨D, J, hcard, hspan⟩ := fourth_exchange d
  refine ⟨Dᶜ, hcard, ?_⟩
  intro z w hz hw
  let f (χ : AddChar (F → Bit) ℂ) := (∏ i ∈ D, factor (z i) (χ (Pi.single i 1))) *
    ∏ i ∈ Dᶜ, factor (z i) (χ (Pi.single i 1)) ^ 2
  let g (χ : AddChar (F → Bit) ℂ) := (∏ i ∈ D, factor (z i) (χ (Pi.single i 1))) *
    ∏ j ∈ J, factor (w j) (χ (d j)) ^ 2
  have cs : (∑ χ, f χ * g χ) ≤
      ((∏ i ∈ Dᶜ, kernel p (z i)) * ∏ j ∈ J, kernel p (w j)) ^ 2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [← pow_mul, mul_pow]
    refine (sum_mul_sq_le_sq_mul_sq univ f g).trans ?_
    exact mul_le_mul (fourth_energy hp hle (fourth_original D) hz hz)
      (fourth_energy hp hle hspan hz hw) (sum_nonneg fun _ _ => sq_nonneg _)
      (pow_nonneg (prod_nonneg fun _ _ => kernel_nonneg hp hle _) _)
  let C := (∏ j ∈ Jᶜ, kernel p (w j)) ^ 2
  calc
    _ ≤ ∑ χ, f χ * g χ * C := by
      refine sum_le_sum fun χ _ => ?_
      have hh : (∏ j ∈ Jᶜ, factor (w j) (χ (d j)) ^ 2) ≤ C := by
        unfold C
        rw [← prod_pow]
        exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ =>
          single_factor_sq hp hle (hw j) χ (d j)
      rw [← D.prod_mul_prod_compl (fun i => factor (z i) (χ (Pi.single i 1)) ^ 2),
        ← J.prod_mul_prod_compl (fun j => factor (w j) (χ (d j)) ^ 2), ← mul_assoc]
      refine (mul_le_mul_of_nonneg_left hh
        (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _)
          (prod_nonneg fun _ _ => sq_nonneg _)) (prod_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
      simp only [f, g, prod_pow]
      ring
    _ = (∑ χ, f χ * g χ) * C := (sum_mul ..).symm
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right cs (show 0 ≤ C from sq_nonneg _)).trans_eq ?_
      rw [← J.prod_mul_prod_compl (fun j => kernel p (w j))]
      unfold C
      ring

end LazyWalk.Exact
