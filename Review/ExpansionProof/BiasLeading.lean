module

public import Review.ExpansionProof.BiasCoefficients

@[expose] public section

/-! # Summing the retained terms over single labels and ordered pairs -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Bias

open Finset Core
open scoped Classical

variable {m : ℕ}

theorem sum_pairs (A : Finset (Fin m)) (f : Finset (Fin m) → ℝ) :
    ∑ D ∈ powersetCard 2 A, f D = ∑ i ∈ A, ∑ j ∈ A with i < j, f {i, j} := by
  let P := (A ×ˢ A).filter fun p => p.1 < p.2
  have hp (p : Fin m × Fin m) : p ∈ P ↔ p.1 ∈ A ∧ p.2 ∈ A.filter (p.1 < ·) := by
    simp [P, and_assoc]
  rw [← sum_finset_product P A (fun i => A.filter (i < ·)) hp (f := fun p => f {p.1, p.2})]
  symm
  apply sum_bij (fun p _ => {p.1, p.2})
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj, hlt⟩ : i ∈ A ∧ j ∈ A ∧ i < j := by simpa [P, and_assoc] using hij
    exact mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hj), card_eq_two.mpr ⟨i, j, hlt.ne, rfl⟩⟩
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl h
    have h₁ : i < j := (mem_filter.mp hij).2
    have h₂ : k < l := (mem_filter.mp hkl).2
    change ({i, j} : Finset (Fin m)) = {k, l} at h
    have h₃ : i = k ∨ i = l := by simpa [h] using (show i ∈ ({i, j} : Finset (Fin m)) by simp)
    have h₄ : j = k ∨ j = l := by simpa [h] using (show j ∈ ({i, j} : Finset (Fin m)) by simp)
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro D hd
    obtain ⟨ha, hd⟩ := mem_powersetCard.mp hd
    obtain ⟨i, j, hne, rfl⟩ := card_eq_two.mp hd
    have hi : i ∈ A := ha (by simp)
    have hj : j ∈ A := ha (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(i, j), by simp [P, hi, hj, h], rfl⟩
    · exact ⟨(j, i), by simp [P, hi, hj, h], pair_comm _ _⟩
  · intros; rfl

/-- The three retained monomials use variables ρ and δ². -/
def low (ρ δ : ℝ) (Z D : Finset (Fin m)) : ℝ :=
  (if D = ∅ then if Z = ∅ then 1 else 0 else 0) +
  (if D = ∅ then if Z.card = 1 then ρ else 0 else 0) +
  (if Z = ∅ then if D.card = 2 then δ^2 else 0 else 0)

theorem sum_low (A : Finset (Fin m)) (ρ δ : ℝ) (f : Finset (Fin m) → Finset (Fin m) → ℝ) :
    (∑ Z ∈ A.powerset, ∑ D ∈ (A \ Z).powerset, low ρ δ Z D * f Z D) =
      f ∅ ∅ + ρ * (∑ i ∈ A, f {i} ∅) +
        δ^2 * ∑ i ∈ A, ∑ j ∈ A with i < j, f ∅ {i, j} := by
  simp only [low, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    empty_mem_powerset, ite_true]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', empty_mem_powerset, ite_true, sdiff_empty]
  rw [← sum_filter, ← sum_filter, ← powersetCard_eq_filter, ← powersetCard_eq_filter,
    powersetCard_one, sum_map, ← mul_sum, ← mul_sum, sum_pairs]
  rfl

theorem sum_one_zero {V : Space m} (hf : 0 < fair V) :
    ∑ i ∈ active V, coeff V {i} ∅ = fair V * (gain V - (active V).card) := by
  rw [gain, mul_sub, mul_sum]
  simp_rw [coeff_one_zero]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (fair V)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  field_simp

theorem sum_two_signs {V : Space m} (hf : 0 < fair V) :
    (∑ i ∈ active V, ∑ j ∈ active V with i < j, coeff V ∅ {i, j}) =
      fair V * sigma V := by
  have ha : ((accepted V).card : ℝ) ≠ 0 := by
    intro h
    rw [fair, h, zero_div] at hf
    exact (lt_irrefl _ hf)
  rw [sigma_eq_sum, mul_left_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_pair V (mem_filter.mp hj).2.ne, fair]
  field_simp

theorem leading_terms {V : Space m} (hf : 0 < fair V) (ρ δ : ℝ) :
    (∑ Z ∈ (active V).powerset, ∑ D ∈ (active V \ Z).powerset,
      low ρ δ Z D * coeff V Z D) =
    fair V * (1 + (gain V - (active V).card) * ρ + sigma V * δ^2) := by
  rw [sum_low, coeff_base, sum_one_zero hf, sum_two_signs hf]
  ring

end FiniteMath.Boundary.Expansion.Bias
end
