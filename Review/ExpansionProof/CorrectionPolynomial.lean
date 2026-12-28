module

public import Review.ExpansionProof.CorrectionLimits
public import Review.ExpansionProof.PartitionSupport
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! # Polynomiality in the number of labels

This constructs ordinary real polynomials for the near-diagonal partition
numbers, the six lift counts, and the full fair coefficient. Evaluation
agrees at every natural number, including impossible indices.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction.Poly

open Polynomial Finset

/-- Polynomial form of the binomial coefficient. -/
def choose (s : ℕ) : ℝ[X] :=
  C (1 / (s.factorial:ℝ)) * ∏ i ∈ range s, (X - C (i:ℝ))

theorem eval_choose (m s : ℕ) : (choose s).eval (m:ℝ) = m.choose s := by
  simp only [choose, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  by_cases h : s ≤ m
  · have he : (∏ i ∈ range s, ((m:ℝ) - i)) = (m.descFactorial s : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact prod_congr rfl fun i hi => (Nat.cast_sub ((mem_range.mp hi).le.trans h)).symm
    rw [he, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  · have hl : m < s := by omega
    rw [prod_eq_zero (mem_range.mpr hl) (sub_self _), Nat.choose_eq_zero_of_lt hl]
    simp

theorem choose_degree (s : ℕ) : (choose s).natDegree ≤ s := by
  unfold choose
  exact natDegree_mul_le.trans (by simp only [natDegree_C, zero_add,
    natDegree_finsetProd_X_sub_C_eq_card, card_range, le_refl])

def series (b : ℕ) (f : ℕ → ℕ) : ℝ[X] :=
  ∑ i ∈ range (b+1), choose i * C (f i : ℝ)

theorem eval_series (b m : ℕ) (f : ℕ → ℕ) :
    (series b f).eval (m:ℝ) = ((∑ i ∈ range (b+1), m.choose i * f i : ℕ) : ℝ) := by
  simp only [series, eval_finsetSum, eval_mul, eval_C, eval_choose, Nat.cast_sum, Nat.cast_mul]

theorem series_degree (b : ℕ) (f : ℕ → ℕ) : (series b f).natDegree ≤ b := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero]
  exact (choose_degree i).trans (Nat.le_of_lt_succ (mem_range.mp hi))

def A (t : ℕ) := series (2*t) (Partition.aCoeff t)

def I (d : ℕ) := series (2*(d+1)) (Partition.iCoeff d)

theorem eval_A (t m : ℕ) : (A t).eval (m:ℝ) = Partition.A t m := by
  rw [A, eval_series, ← Partition.A_choose]

theorem eval_I (d m : ℕ) : (I d).eval (m:ℝ) = Partition.I d m := by
  rw [I, eval_series, ← Partition.I_choose]

theorem degree_A (t : ℕ) : (A t).natDegree ≤ 2*t := series_degree _ _

theorem degree_I (d : ℕ) : (I d).natDegree ≤ 2*(d+1) := series_degree _ _

def row (d r s u : ℕ) : ℝ[X] :=
  if r ≤ d then
    A (d-r) * ((choose s).comp (X - C ((d-r:ℕ):ℝ)) * C (u:ℝ))
  else 0

theorem eval_row (m d r s u : ℕ) (hrs : r < s) :
    (row d r s u).eval (m:ℝ) = Lift.term m d r s u := by
  by_cases hr : r ≤ d
  · simp only [row, ite_eq_left hr, eval_mul, eval_A, eval_comp, eval_sub, eval_X, eval_C]
    by_cases hd : d ≤ m
    · rw [← Nat.cast_sub (by omega : d-r ≤ m), eval_choose, term_eq hd hr]
      push_cast
      rfl
    · have hm : m - d + r < s := by omega
      rw [Lift.term, ite_eq_left hr, Nat.choose_eq_zero_of_lt hm, zero_mul, mul_zero, Nat.cast_zero]
      by_cases hk : d-r ≤ m
      · rw [← Nat.cast_sub hk, eval_choose, Nat.choose_eq_zero_of_lt (by omega : m-(d-r) < s)]
        simp
      · simp [Partition.A, hk]
  · simp [row, Lift.term, hr]

def B (d : ℕ) : ℝ[X] :=
  row d 1 5 80 + row d 2 6 1440 + row d 3 7 13440 + row d 4 8 26880 +
    row d 2 8 26880 + row d 3 8 161280

theorem eval_B (d m : ℕ) : (B d).eval (m:ℝ) = Lift.sixRows m d := by
  simp only [B, eval_add, eval_row _ _ 1 5 _ (by decide), eval_row _ _ 2 6 _ (by decide),
    eval_row _ _ 3 7 _ (by decide), eval_row _ _ 4 8 _ (by decide),
    eval_row _ _ 2 8 _ (by decide), eval_row _ _ 3 8 _ (by decide), Lift.sixRows, Nat.cast_add]

/-- The full polynomial in the ambient row count m. -/
def P (d j : ℕ) (e : ℝ) : ℝ[X] :=
  C (c j) * (B d - I d + C e * A (d+1)) +
    if j = 1 then C ((2:ℝ)^(d+1)) * (A (d+1)).comp (X + C 1) else 0

theorem eval_P (d j m : ℕ) (e : ℝ) :
    (P d j e).eval (m:ℝ) = polynomial d j m e := by
  simp only [P, polynomial, Correction.coeff, eval_add, eval_mul, eval_sub, eval_C, eval_B,
    eval_I, eval_A]
  split
  · rw [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add_one, eval_A]
  · rw [eval_zero]

end FiniteMath.Boundary.Expansion.Correction.Poly
end
