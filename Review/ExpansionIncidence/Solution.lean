module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! Incidence weights for finite unions of downward closed families of witnesses. -/

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Incidence

open Finset
open scoped Classical

/-- Every finite partial order admits weights summing to one below each witness. -/
theorem exists_weights (W : Type*) [Fintype W] [PartialOrder W] :
    ∃ w : W → ℝ, ∀ j, (∑ i, if i ≤ j then w i else 0) = 1 := by
  let step : ∀ j : W, (∀ i : W, i < j → ℝ) → ℝ :=
    fun j prev => 1 - ∑ i : W, if h : i < j then prev i h else 0
  let w := WellFoundedLT.fix (motive := fun _ : W => ℝ) step
  have hw (j : W) : w j = 1 - ∑ i : W, if i < j then w i else 0 := by
    simpa only [w, step, dite_eq_ite] using
      (WellFoundedLT.fix_eq (motive := fun _ : W => ℝ) step j)
  refine ⟨w, fun j => ?_⟩
  calc
    (∑ i, if i ≤ j then w i else 0) =
        ∑ i, ((if i = j then w i else 0) + (if i < j then w i else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst i
        simp
      · simp [lt_iff_le_and_ne, hij]
    _ = w j + (∑ i, if i < j then w i else 0) := by simp [sum_add_distrib]
    _ = 1 := eq_sub_iff_add_eq.mp (hw j)

variable {Ω W : Type*} [PartialOrder W]

/-- Two occurring witnesses have no common upper bound that also occurs. -/
def bad (E : Ω → W → Prop) (x : Ω) : Prop :=
  ∃ i j, E x i ∧ E x j ∧ ¬ ∃ k, E x k ∧ i ≤ k ∧ j ≤ k

/-- The mass of a predicate under finite weights. -/
def mass [Fintype Ω] (μ : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ x, if A x then μ x else 0

variable [Fintype W]

/-- Every nonempty family of occurring witnesses outside the bad event has a greatest member. -/
theorem greatest_witness (E : Ω → W → Prop) (x : Ω)
    (hne : ∃ i, E x i) (hgood : ¬ bad E x) :
    ∃ j, E x j ∧ ∀ i, E x i → i ≤ j := by
  obtain ⟨j, hj, hmax⟩ := (Set.toFinite {i | E x i}).exists_maximal hne
  refine ⟨j, hj, fun i hi => ?_⟩
  have hu : ∃ k, E x k ∧ i ≤ k ∧ j ≤ k := by
    by_contra hn
    exact hgood ⟨i, j, hi, hj, hn⟩
  obtain ⟨k, hk, hik, hjk⟩ := hu
  exact hik.trans (hmax hk hjk)

/-- The absolute error in the incidence sum is controlled by the mass of the bad event.
The weights on outcomes need only be nonnegative. -/
theorem incidence_bound [Fintype Ω] (μ : Ω → ℝ) (E : Ω → W → Prop) (w : W → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hdown : ∀ x i j, i ≤ j → E x j → E x i)
    (hw : ∀ j, (∑ i, if i ≤ j then w i else 0) = 1) :
    |mass μ (fun x => ∃ i, E x i) - ∑ i, w i * mass μ (fun x => E x i)| ≤
      (1 + ∑ i, |w i|) * mass μ (bad E) := by
  have hswap : (∑ i, w i * mass μ (fun x => E x i)) =
      ∑ x, (∑ i, if E x i then w i else 0) * μ x := by
    simp only [mass, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : E x i <;> simp [hi]
  rw [hswap]
  unfold mass
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases hb : bad E x
  · have he : ∃ i, E x i := by
      obtain ⟨i, _, hi, _⟩ := hb
      exact ⟨i, hi⟩
    rw [ite_eq_left he, ite_eq_left hb, ← one_sub_mul, abs_mul]
    rw [abs_of_nonneg (hμ x)]
    refine mul_le_mul_of_nonneg_right ?_ (hμ x)
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_neg]
    refine add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    by_cases hi : E x i <;> simp [hi]
  · rw [ite_eq_right hb, mul_zero]
    by_cases he : ∃ i, E x i
    · obtain ⟨j, hj, hmax⟩ := greatest_witness E x he hb
      have hiff (i : W) : E x i ↔ i ≤ j := ⟨hmax i, fun hij => hdown x i j hij hj⟩
      rw [ite_eq_left he]
      simp_rw [hiff]
      rw [hw j, one_mul, sub_self, abs_zero]
    · have hn (i : W) : ¬ E x i := fun hi => he ⟨i, hi⟩
      simp [hn]

#print axioms exists_weights
#print axioms greatest_witness
#print axioms incidence_bound

end FiniteMath.Review.ExpansionIndex.Incidence
end
