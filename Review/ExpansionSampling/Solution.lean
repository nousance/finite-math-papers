module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Optimal conditional sampling on a finite union of witnesses

Let p be a probability mass function on a finite space Ω. The target is p
conditioned on F. A witness i accepts the event A i. Witnesses can overlap,
and do not have to imply F. Choose i with probability proportional to its
mass, then condition p on A i. If the total witness mass is positive and at
most p(F), this procedure is optimal in total variation among all probability
laws supported on the union. In the matrix application, the inequality on
the total mass is proved separately, on paper.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionSampling

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

def law (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def mass (p : Ω → ℝ) (F : Ω → Bool) : ℝ :=
  ∑ x, if F x then p x else 0

def conditional (p : Ω → ℝ) (F : Ω → Bool) (x : Ω) : ℝ :=
  (if F x then p x else 0) / mass p F

def count (A : ι → Ω → Bool) (x : Ω) : ℕ :=
  ∑ i, if A i x then 1 else 0

def totalMass (p : Ω → ℝ) (A : ι → Ω → Bool) : ℝ :=
  ∑ i, mass p (A i)

def mixture (p : Ω → ℝ) (A : ι → Ω → Bool) (x : Ω) : ℝ :=
  ∑ i, (mass p (A i) / totalMass p A) * conditional p (A i) x

def missed (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, if count A x = 0 then conditional p F x else 0

def tv (u v : Ω → ℝ) : ℝ :=
  (∑ x, |u x - v x|) / 2

def supported (q : Ω → ℝ) (A : ι → Ω → Bool) : Prop :=
  ∀ x, count A x = 0 → q x = 0

def uncovered (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, if count A x = 0 then (if F x then p x else 0) else 0

def outside (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, if count A x = 0 then 0 else (if F x then 0 else p x)

def pairMass (p : Ω → ℝ) (A : ι → Ω → Bool) : ℝ :=
  ∑ x, p x * ((count A x).choose 2 : ℝ)

theorem conditional_law (p : Ω → ℝ) (F : Ω → Bool)
    (hp : law p) (hf : 0 < mass p F) : law (conditional p F) := by
  constructor
  · intro x
    apply div_nonneg _ hf.le
    split
    · exact hp.1 x
    · exact le_rfl
  · unfold conditional
    rw [← Finset.sum_div]
    exact div_self hf.ne'

theorem tv_positive {u v : Ω → ℝ} (hu : law u) (hv : law v) :
    tv u v = ∑ x, max (u x - v x) 0 := by
  have identity (x : Ω) :
      |u x - v x| = 2 * max (u x - v x) 0 - (u x - v x) := by
    rcases le_total (u x - v x) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
  unfold tv
  simp_rw [identity]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu.2, hv.2, ← Finset.mul_sum]
  ring

theorem total_count (p : Ω → ℝ) (A : ι → Ω → Bool) :
    totalMass p A = ∑ x, p x * count A x := by
  unfold totalMass mass count
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A i x = true <;> simp [h]

theorem count_excess (n : ℕ) : n - 1 ≤ n.choose 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.succ_sub_one]
    exact Nat.le_add_right _ _

/-- The overcount in the sum of witness masses is controlled by pairs and
the witnesses outside the target. The left inequality needs no disjointness. -/
theorem signed_error (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool)
    (hp : law p) :
    0 ≤ uncovered p F A - (mass p F - totalMass p A) ∧
    uncovered p F A - (mass p F - totalMass p A) ≤ outside p F A + pairMass p A := by
  have h : uncovered p F A - (mass p F - totalMass p A) =
      outside p F A + ∑ x, p x * ((count A x - 1 : ℕ) : ℝ) := by
    rw [total_count]
    unfold uncovered mass outside
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hz : count A x = 0
    · simp [hz]
    · have h1 := Nat.one_le_iff_ne_zero.mpr hz
      rw [ite_eq_right hz, ite_eq_right hz, Nat.cast_sub h1, Nat.cast_one]
      cases hfx : F x <;> simp <;> ring
  rw [h]
  constructor
  · apply add_nonneg
    · apply Finset.sum_nonneg
      intro x _
      split
      · exact le_rfl
      · split
        · exact le_rfl
        · exact hp.1 x
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (Nat.cast_nonneg _)
  · apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count_excess (count A x))) (hp.1 x)

/-- The probability of a point under the mixture counts every accepting witness. -/
theorem mixture_formula (p : Ω → ℝ) (A : ι → Ω → Bool)
    (hA : ∀ i, 0 < mass p (A i)) (x : Ω) :
    mixture p A x = p x * count A x / totalMass p A := by
  unfold mixture count
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (hA i).ne'
  unfold conditional
  by_cases h : A i x = true
  · simp only [h, ite_true, Nat.cast_one, mul_one]
    rw [div_mul_div_comm, mul_comm (totalMass p A), mul_div_mul_left _ _ hi]
  · simp [h]

/-- The normalized union mixture minimizes total variation, with an explicit value. -/
theorem tv_optimal (p : Ω → ℝ) (F : Ω → Bool) (A : ι → Ω → Bool)
    (hp : law p) (hA : ∀ i, 0 < mass p (A i))
    (ht : 0 < totalMass p A) (hdom : totalMass p A ≤ mass p F) :
    law (conditional p F) ∧ law (mixture p A) ∧ supported (mixture p A) A ∧
    tv (conditional p F) (mixture p A) = missed p F A ∧
    ∀ q : Ω → ℝ, law q → supported q A →
      tv (conditional p F) (mixture p A) ≤ tv (conditional p F) q := by
  have hF := lt_of_lt_of_le ht hdom
  have hu := conditional_law p F hp hF
  have hv : law (mixture p A) := by
    constructor
    · intro x
      rw [mixture_formula p A hA]
      exact div_nonneg (mul_nonneg (hp.1 x) (Nat.cast_nonneg _)) ht.le
    · unfold mixture
      rw [Finset.sum_comm]
      calc
        _ = ∑ i, mass p (A i) / totalMass p A := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, (conditional_law p (A i) hp (hA i)).2, mul_one]
        _ = 1 := by rw [← Finset.sum_div]; exact div_self ht.ne'
  have hs : supported (mixture p A) A := by
    intro x hx
    rw [mixture_formula p A hA, hx]
    simp
  have heq : tv (conditional p F) (mixture p A) = missed p F A := by
    rw [tv_positive hu hv]
    unfold missed
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hz : count A x = 0
    · rw [hs x hz, ite_eq_left hz, sub_zero, max_eq_left (hu.1 x)]
    · rw [ite_eq_right hz, max_eq_right]
      apply sub_nonpos.mpr
      rw [mixture_formula p A hA]
      calc
        conditional p F x ≤ p x / mass p F := by
          apply div_le_div_of_nonneg_right _ hF.le
          split
          · exact le_rfl
          · exact hp.1 x
        _ ≤ p x / totalMass p A := div_le_div_of_nonneg_left (hp.1 x) ht hdom
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ ht.le
          apply le_mul_of_one_le_right (hp.1 x)
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  refine ⟨hu, hv, hs, heq, ?_⟩
  intro q hq hqs
  rw [heq, tv_positive hu hq]
  unfold missed
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hz : count A x = 0
  · rw [hqs x hz, ite_eq_left hz, sub_zero]
    exact le_max_left _ _
  · rw [ite_eq_right hz]
    exact le_max_right _ _

#print axioms signed_error
#print axioms mixture_formula
#print axioms tv_optimal

end FiniteMath.Review.ExpansionSampling
end
