module

public import FiniteMath.FiniteLaw.JSSBlock
public import FiniteMath.FiniteLaw.JSSTuning

@[expose] public section

/-!
# Truncation from the collision moment

The first mask is kept with its original mass below a fixed threshold.
The same collision moment controls the maximum atom of the last block.
No concentration theorem or entropy rate assumption enters these estimates.
-/

namespace JSS
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {q k a b : ℕ} {w : ι → ℝ} {δ h : ℝ}

/-- Typicality is a test only on the first block. -/
def firstTypical (w : ι → ℝ) (q : ℕ) (δ h : ℝ) (x : Fin a → ι) : Prop :=
  maskWeight w x ≤ firstCap q δ h a

/-- The retained first-mask law is a subprobability. -/
def truncatedLaw (w : ι → ℝ) (q : ℕ) (δ h : ℝ) (x : Fin a → ι) : ℝ :=
  if firstTypical w q δ h x then maskWeight w x else 0

theorem truncatedLaw_nonneg (hpos : ∀ i, 0 < w i) (x : Fin a → ι) :
    0 ≤ truncatedLaw w q δ h x := by
  unfold truncatedLaw
  split
  · exact maskWeight_nonneg (fun i => (hpos i).le) x
  · exact le_rfl

theorem truncatedLaw_le_weight (hpos : ∀ i, 0 < w i) (x : Fin a → ι) :
    truncatedLaw w q δ h x ≤ maskWeight w x := by
  unfold truncatedLaw
  split
  · exact le_rfl
  · exact maskWeight_nonneg (fun i => (hpos i).le) x

theorem truncatedLaw_le_cap (w : ι → ℝ) (q : ℕ) (δ h : ℝ) (x : Fin a → ι) :
    truncatedLaw w q δ h x ≤ firstCap q δ h a := by
  unfold truncatedLaw
  split
  · exact ‹firstTypical w q δ h x›
  · exact Real.rpow_nonneg (Nat.cast_nonneg q) _

variable [Fintype ι]

theorem truncatedLaw_mass_le (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (q : ℕ) (δ h : ℝ) (a : ℕ) : (∑ x : Fin a → ι, truncatedLaw w q δ h x) ≤ 1 :=
  (sum_le_sum fun x _ => truncatedLaw_le_weight hpos x).trans_eq (maskWeight_sum hsum a)

/-- Exact power sum, including the empty retained index set of length zero. -/
theorem maskWeight_moment (w : ι → ℝ) (k a : ℕ) :
    (∑ x : Fin a → ι, maskWeight w x ^ (k+1)) = (∑ i, w i ^ (k+1)) ^ a := by
  unfold maskWeight
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin a => ι) (fun _ i => w i ^ (k+1))]
  simp

/-- Strictly heavier masks have the stated total mass after scaling by
the kth power of any nonnegative threshold. -/
theorem maskWeight_upper_tail (hw : ∀ i, 0 ≤ w i) (k a : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    T ^ k * (∑ x : Fin a → ι, if T < maskWeight w x then maskWeight w x else 0)
      ≤ (∑ i, w i ^ (k+1)) ^ a := by
  rw [mul_sum, ← maskWeight_moment]
  apply sum_le_sum
  intro x _
  have hx := maskWeight_nonneg hw x
  split
  · rename_i ht
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT ht.le k) hx
  · rw [mul_zero]
    exact pow_nonneg hx _

variable [Fact q.Prime]

private theorem truncation_base_one (q : ℕ) [Fact q.Prime] : (1 : ℝ) ≤ q :=
  by exact_mod_cast (Fact.out : q.Prime).one_lt.le

/-- Rearrange the two real exponents before canceling the threshold. -/
theorem firstCap_mul_badCap (q k : ℕ) [Fact q.Prime] (δ h : ℝ) (a : ℕ) :
    firstCap q δ h a ^ k * badCap q k δ h a = (((q : ℝ) ^ (-h)) ^ k) ^ a := by
  have hq : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one (truncation_base_one q)
  unfold firstCap badCap
  rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq,
    ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast hq.le]
  congr 1
  ring

/-- Atypical first masks cost at most q to the power −δkha/4. -/
theorem truncation_bad_mass (hpos : ∀ i, 0 < w i)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k) (δ : ℝ) (a : ℕ) :
    (∑ x : Fin a → ι, if firstCap q δ h a < maskWeight w x then maskWeight w x else 0)
      ≤ badCap q k δ h a := by
  have hq : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one (truncation_base_one q)
  have hT : 0 < firstCap q δ h a := Real.rpow_pos_of_pos hq _
  apply le_of_mul_le_mul_left _ (pow_pos hT k)
  rw [firstCap_mul_badCap]
  exact (maskWeight_upper_tail (fun i => (hpos i).le) k a hT.le).trans
    (pow_le_pow_left₀ (sum_nonneg fun i _ => pow_nonneg (hpos i).le _) hm a)

/-- Predicate version for a fixed row layout. -/
theorem truncation_not_typical (hpos : ∀ i, 0 < w i)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k) (δ : ℝ) (a : ℕ) :
    (∑ x : Fin a → ι, if ¬firstTypical w q δ h x then maskWeight w x else 0)
      ≤ badCap q k δ h a := by
  simpa only [firstTypical, not_le] using truncation_bad_mass hpos hm δ a

/-- The retained mass is within the exceptional probability of one. -/
theorem truncatedLaw_mass_ge (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k) (δ : ℝ) (a : ℕ) :
    1 - badCap q k δ h a ≤ ∑ x : Fin a → ι, truncatedLaw w q δ h x := by
  have hsplit : (∑ x : Fin a → ι, truncatedLaw w q δ h x) +
      (∑ x : Fin a → ι, if ¬firstTypical w q δ h x then maskWeight w x else 0) = 1 := by
    rw [← sum_add_distrib, ← maskWeight_sum hsum a]
    apply sum_congr rfl
    intro x _
    by_cases ht : firstTypical w q δ h x <;> simp [truncatedLaw, ht]
  rw [sub_le_iff_le_add]
  exact hsplit.ge.trans (add_le_add_right (truncation_not_typical hpos hm δ a) _)

/-- An individual letter has mass at most q to the power −h/2. -/
theorem truncation_letter_bound (hpos : ∀ i, 0 < w i) (hk : 0 < k) (hh : 0 < h)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k) (i : ι) :
    w i ≤ (q : ℝ) ^ (-(h/2)) := by
  have hq := truncation_base_one q
  have hq' : 0 ≤ (q : ℝ) := zero_le_one.trans hq
  apply (pow_le_pow_iff_left₀ (hpos i).le (Real.rpow_nonneg hq' _) (Nat.succ_ne_zero k)).mp
  have hsum := single_le_sum (f := fun i => w i ^ (k+1))
    (fun i _ => pow_nonneg (hpos i).le _) (mem_univ i)
  refine (hsum.trans hm).trans ?_
  rw [← Real.rpow_mul_natCast hq', ← Real.rpow_mul_natCast hq']
  apply Real.rpow_le_rpow_of_exponent_le hq
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  nlinarith

/-- The product atom bound for the final mask. -/
theorem last_block_pointwise (hpos : ∀ i, 0 < w i) (hk : 0 < k) (hh : 0 < h)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k) (x : Fin b → ι) :
    maskWeight w x ≤ lastCap q h b := by
  refine (maskWeight_le_pow (fun i => (hpos i).le)
    (truncation_letter_bound hpos hk hh hm) x).trans_eq ?_
  unfold lastCap
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
  congr 1
  ring

end
end JSS
