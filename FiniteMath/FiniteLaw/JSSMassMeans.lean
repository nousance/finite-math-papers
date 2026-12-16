module

public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# Product estimates from integer moments

For d factors with d ≤ k, pad the list with k − d copies of the moment
scale. The argument is finite and does not require independence.
-/

namespace JSS
open Finset
noncomputable section

/-- AM-GM in the form convenient for fixed integer moments. -/
theorem sparse_amgm {J : Type} [Fintype J] {k : ℕ} (hk : 0 < k)
    (hc : Fintype.card J = k) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (k : ℝ) * (∏ j, x j) ≤ ∑ j, x j ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : (∑ _j : J, (k : ℝ)⁻¹) = 1 := by
    simp [hc, hk'.ne']
  have h := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : J => (k : ℝ)⁻¹) (fun j => x j ^ k)
    (fun _ _ => (inv_nonneg.mpr hk'.le)) hsum (fun i _ => pow_nonneg (hx i) _)
  have hpow (i : J) : (x i ^ k) ^ (k : ℝ)⁻¹ = x i :=
    Real.pow_rpow_inv_natCast (hx i) hk.ne'
  simp_rw [hpow, ← mul_sum] at h
  exact (le_inv_mul_iff₀ hk').mp h

/-- Integer Young inequality obtained by using one x and k copies of y. -/
theorem sparse_young (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k : ℝ) + 1) * (x * y ^ k) ≤ x ^ (k + 1) + k * y ^ (k + 1) := by
  let u : Unit ⊕ Fin k → ℝ := Sum.elim (fun _ => x) (fun _ => y)
  have hu : ∀ i, 0 ≤ u i := by
    rintro (_ | _)
    · exact hx
    · exact hy
  have hc : Fintype.card (Unit ⊕ Fin k) = k + 1 := by simp [Nat.add_comm]
  simpa [u, Fintype.prod_sum_type, Fintype.sum_sum_type] using
    sparse_amgm (Nat.succ_pos k) hc u hu

/-- Average a product whose number of factors equals the moment order. -/
theorem sparse_product_full {J X : Type} [Fintype J] [Fintype X] {k : ℕ}
    (hk : 0 < k) (hc : Fintype.card J = k)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (f : J → X → ℝ)
    (hf : ∀ j x, 0 ≤ f j x) {C : ℝ}
    (hm : ∀ j, (∑ x, p x * f j x ^ k) ≤ C) :
    (∑ x, p x * ∏ j, f j x) ≤ C := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ hk'
  calc
    _ = ∑ x, p x * ((k : ℝ) * ∏ j, f j x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ ≤ ∑ x, p x * ∑ j, f j x ^ k := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sparse_amgm hk hc (fun j => f j x) (fun j => hf j x)) (hp x)
    _ = ∑ j, ∑ x, p x * f j x ^ k := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _j : J, C := sum_le_sum fun j _ => hm j
    _ = _ := by simp [hc]

/-- The padded product bound. The d=0 case is included. -/
theorem sparse_product {J X : Type} [Fintype J] [Fintype X] {k : ℕ} {β : ℝ}
    (hk : 0 < k) (hc : Fintype.card J ≤ k) (hb : 0 < β)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (f : J → X → ℝ) (hf : ∀ j x, 0 ≤ f j x)
    (hm : ∀ j, (∑ x, p x * f j x ^ k) ≤ β ^ k) :
    (∑ x, p x * ∏ j, f j x) ≤ β ^ Fintype.card J := by
  let g : J ⊕ Fin (k - Fintype.card J) → X → ℝ :=
    Sum.elim f (fun _ _ => β)
  have hg : ∀ j x, 0 ≤ g j x := by
    rintro (j | _) x
    · exact hf j x
    · exact hb.le
  have hm' : ∀ j, (∑ x, p x * g j x ^ k) ≤ β ^ k := by
    rintro (j | _)
    · exact hm j
    · simp [g, ← sum_mul, hs]
  have hcard : Fintype.card (J ⊕ Fin (k - Fintype.card J)) = k := by
    simp [Nat.add_sub_of_le hc]
  have h := sparse_product_full hk hcard p hp g hg hm'
  apply le_of_mul_le_mul_right _ (pow_pos hb (k - Fintype.card J))
  rw [← pow_add, Nat.add_sub_of_le hc, sum_mul]
  simpa [g, Fintype.prod_sum_type, mul_assoc] using h

end
end JSS
