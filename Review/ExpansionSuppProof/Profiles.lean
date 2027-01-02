module

public import Review.ExpansionProof.GainOrientation
public import Review.ExpansionProof.MarkedAssignments
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # The sum over signed copy systems by block sizes -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Finset Function Core Partition Sixth.Triples Marked
open scoped Classical

variable {s k d : ℕ}

/-- The orientation sum of one block of size l, as in the paper. -/
def block (l : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 l, ((l-1).choose (i-1) : ℝ) * Real.exp (2 * ((2*(i:ℝ) - l)^2 - l) * t)

theorem block_factor {l : ℕ} (hl : 1 ≤ l) (t : ℝ) : 2^l * blockFactor l t = 2 * block l t := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hl
  let f : ℕ → ℝ := fun i => Real.exp (2 * ((2*(i:ℝ) - (a+1:ℕ))^2 - (a+1:ℕ)) * t)
  have hs {i : ℕ} (hi : i ≤ a+1) : f (a+1-i) = f i := by
    change Real.exp _ = Real.exp _
    rw [Nat.cast_sub hi]
    congr 1
    ring
  have h1 : 2^(a+1) * blockFactor (a+1) t = ∑ i ∈ range (a+2), ((a+1).choose i : ℝ) * f i := by
    rw [blockFactor, mul_div_cancel₀ _ (by positivity)]
    refine sum_congr rfl fun i _ => ?_
    congr 2
    ring
  have h2 : block (a+1) t = ∑ i ∈ range (a+1), (a.choose i : ℝ) * f (i+1) := by
    refine sum_nbij' (fun i => i-1) (fun i => i+1) ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => mem_range.mpr (by have := mem_Icc.mp hi; omega)
    · exact fun i hi => mem_Icc.mpr (by have := mem_range.mp hi; omega)
    · exact fun i hi => by have := mem_Icc.mp hi; omega
    · exact fun i _ => rfl
    · intro i hi
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp hi).1
      rfl
  have h3 : ∑ i ∈ range (a+1), (a.choose i : ℝ) * f i = block (a+1) t := by
    rw [h2, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show a + 1 - 1 - i = a - i by omega, Nat.choose_symm hi',
      ← hs (show a - i ≤ a + 1 by omega), show a + 1 - (a - i) = i + 1 by omega]
  rw [h1, sum_range_succ', two_mul]
  nth_rw 1 [h2]
  rw [← h3]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right]
  have h4 : ∑ i ∈ range (a+1), (a.choose (i+1) : ℝ) * f (i+1) + (1:ℕ) * f 0 =
      ∑ i ∈ range (a+1), (a.choose i : ℝ) * f i := by
    have h5 := sum_range_succ' (fun i => (a.choose i : ℝ) * f i) (a+1)
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right] at h5
    exact h5.symm
  rw [add_assoc, h4]

/-- The sum over assignments of labels to named blocks. -/
def raw (s k : ℕ) (g : ℕ → ℝ) : ℝ := ∑ u ∈ assignments s k, ∏ j, g (sizes u j)

/-! ## Orientations -/

theorem sigma_presentation {D : Presentation s k} (h : D ∈ presentations s k) :
    sigma (allowed D) = 2 * ∑ b, ((∑ i ∈ fiber D.1 b, sign (D.2 i))^2 - (sizes D.1 b : ℝ)) := by
  rw [allowed_normalize h, SignedCopy.copy_sigma]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  have hl : (normalize h).labels b = fiber D.1 b := by
    ext i
    rw [SignedCopy.mem_labels, mem_fiber]
    rfl
  have hz : (normalize h).size b = sizes D.1 b := size_eq (normalize h) b
  rw [hl, hz]
  have he : ∑ i ∈ fiber D.1 b, sign ((normalize h).orient i) =
      sign (D.2 (surjInv (onto h) b)) * ∑ i ∈ fiber D.1 b, sign (D.2 i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    change sign (D.2 i == D.2 (surjInv (onto h) (D.1 i))) = _
    rw [mem_fiber.mp hi]
    cases D.2 i <;> cases D.2 (surjInv (onto h) b) <;>
      norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  rw [he, mul_pow, pow_two (sign _), Core.sign_mul_self, one_mul]

theorem orientation_sum (u : Fin s → Fin k) (t : ℝ) :
    ∑ o : Fin s → Bool, Real.exp
      (2 * (∑ b, ((∑ i ∈ fiber u b, sign (o i))^2 - (sizes u b : ℝ))) * t) =
      ∏ b, (2^sizes u b * blockFactor (sizes u b) t) := by
  let e : (Fin s → Bool) ≃ ((b : Fin k) → {i // u i = b} → Bool) :=
    ((Equiv.sigmaFiberEquiv u).arrowCongr (Equiv.refl Bool)).symm.trans
      (Equiv.piCurry fun _ _ => Bool)
  have hc (b) : Fintype.card {i // u i = b} = sizes u b := Fintype.card_subtype _
  have h1 (b) : 2^sizes u b * blockFactor (sizes u b) t =
      ∑ x : {i // u i = b} → Bool, Orientation.weight t x := by
    have h := Orientation.all_signs {i // u i = b} t
    rw [hc, Fintype.card_fun, Fintype.card_bool, hc, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_iff (by positivity)] at h
    rw [h, mul_comm]
  simp_rw [h1]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun o => ?_
  rw [mul_right_comm, mul_sum, Real.exp_sum]
  refine prod_congr rfl fun b _ => ?_
  have h2 : ∑ i ∈ fiber u b, sign (o i) = ∑ i : {i // u i = b}, sign (o i.val) :=
    sum_subtype _ (fun _ => mem_fiber) _
  rw [h2, Orientation.weight, hc]
  rfl

/-- The sum over fully active signed copy systems, with k! namings of the blocks. -/
theorem family_sum (hs : k + d = s) (t : ℝ) :
    k.factorial * ∑ W ∈ fullFamily s d, Real.exp (sigma W * t) = raw s k (fun l => block l t) := by
  have hm : ∀ D ∈ presentations s k, allowed D ∈ fullFamily s d := by
    intro D hD
    rw [allowed_normalize hD, fullFamily, mem_filter, mem_family, full_iff]
    refine ⟨⟨_, normalize hD, hs, rfl⟩, fun j => ?_⟩
    rw [size_eq]
    exact mem_presentations.mp hD j
  have h1 : ∑ D ∈ presentations s k, Real.exp (sigma (allowed D) * t) =
      (k.factorial * 2^k) * ∑ W ∈ fullFamily s d, Real.exp (sigma W * t) := by
    rw [← sum_fiberwise_of_maps_to hm, mul_sum]
    refine sum_congr rfl fun W hW => ?_
    obtain ⟨hw, ha⟩ := mem_filter.mp hW
    obtain ⟨l, C, hl, rfl⟩ := mem_family.mp hw
    obtain rfl : l = k := by omega
    rw [sum_congr rfl fun D h => by rw [(mem_filter.mp h).2], sum_const, card_fiber C ha,
      nsmul_eq_mul]
    push_cast
    rfl
  have h2 : ∑ D ∈ presentations s k, Real.exp (sigma (allowed D) * t) =
      2^k * raw s k (fun l => block l t) := by
    rw [raw, mul_sum, sum_congr rfl fun D h => by rw [sigma_presentation h], presentations,
      sum_product]
    refine sum_congr rfl fun u hu => ?_
    rw [orientation_sum]
    rw [prod_congr rfl fun b _ => block_factor (by
      have := mem_assignments.mp hu b
      omega) t, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h3 : (2:ℝ)^k ≠ 0 := by positivity
  apply mul_left_cancel₀ h3
  rw [← h2, h1]
  ring

end FiniteMath.Boundary.Expansion.Supp
end
