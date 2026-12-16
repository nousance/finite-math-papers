module

public import FiniteMath.FiniteLaw.JSSRowSplit

@[expose] public section

/-!
# A shifted row costs at most the largest unshifted target mass

Averaging over the independent pivot letters produces a convex combination
of three-block masses. Taking their maximum works even if the maximizing
target or the deterministic shifts vary with the graph.
-/

noncomputable section
namespace JSS
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {q J n r a b : ℕ}

/-- Finite product expectation in the four groups of coordinates. -/
theorem row_weighted_split (w : ι → ℝ) (E : LiftOrder n r a b)
    (f : (Fin n → ι) → ℝ) :
    (∑ x, rowWeight w x * f x) =
      ∑ p, maskWeight w p * ∑ x, maskWeight w x * ∑ y, maskWeight w y *
        ∑ t, maskWeight w t * f ((splitRow ι E).symm (p, x, y, t)) := by
  rw [← (splitRow ι E).symm.sum_comp (fun x ↦ rowWeight w x * f x)]
  simp only [Fintype.sum_prod_type, mul_sum, rowWeight_split w E, Equiv.apply_symm_apply, mul_assoc]

/-- The marginal distribution on the first nonpivot mask is unchanged. -/
theorem rowTypical_mass (w : ι → ℝ) (hsum : ∑ i, w i = 1)
    (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop) :
    hitMass (rowWeight w) (rowTypical E T) = hitMass (maskWeight w) T := by
  rw [hitMass, row_weighted_split w E]
  simp only [rowTypical_iff, Equiv.apply_symm_apply, ← sum_mul, maskWeight_sum hsum, one_mul,
    hitMass]

/-- The discarded mass has the form used by the truncation estimate. -/
theorem rowTypical_bad_mass (w : ι → ℝ) (hsum : ∑ i, w i = 1)
    (E : LiftOrder n r a b) (T : (Fin a → ι) → Prop) [DecidablePred T] :
    hitMass (rowWeight w) (fun x ↦ ¬ rowTypical E T x) =
      ∑ y : Fin a → ι, if ¬ T y then maskWeight w y else 0 := by
  change hitMass (rowWeight w) (rowTypical E (fun y ↦ ¬ T y)) = _
  rw [rowTypical_mass w hsum E, hitMass]
  apply sum_congr rfl
  intro x _
  by_cases ht : T x <;> simp [flag, ht]

private theorem flag_inter (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> simp [flag, hp]

variable [Fact q.Prime]

/-- Exact decomposition into a mixture over the pivot letters.
No normalization of the first mask is used. -/
theorem rowHits_mass_eq (w : ι → ℝ) (A : ι → ℤ_[q]) (s : Fin n → ℤ_[q])
    (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (T : (Fin a → ι) → Prop) :
    hitMass (rowWeight w) (fun x ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A s x)) =
      ∑ p, maskWeight w p *
        blockMass w A (fun x ↦ maskWeight w x * flag (T x)) V (rowTarget A s E V p) := by
  rw [hitMass, row_weighted_split w E]
  simp only [rowTypical_iff, rowHits_shifted_iff, Equiv.apply_symm_apply, flag_inter, blockMass,
    mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- Uniform in the shifts, at any fixed graph and layout. -/
theorem rowHits_mass_le_peakMass (w : ι → ℝ) (hpos : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (A : ι → ℤ_[q]) (s : Fin n → ℤ_[q])
    (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (T : (Fin a → ι) → Prop) :
    hitMass (rowWeight w) (fun x ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A s x)) ≤
      peakMass w A (fun x ↦ maskWeight w x * flag (T x)) V := by
  rw [rowHits_mass_eq]
  refine (sum_le_sum (fun p _ ↦ mul_le_mul_of_nonneg_left
    (blockMass_le_peakMass w A _ V (rowTarget A s E V p))
    (maskWeight_nonneg (fun i ↦ (hpos i).le) p))).trans_eq ?_
  rw [← sum_mul, maskWeight_sum hsum, one_mul]

/-- The same estimate with the truncated law written using an if-expression. -/
theorem rowHits_mass_le_peakMass_ite (w : ι → ℝ) (hpos : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) (A : ι → ℤ_[q]) (s : Fin n → ℤ_[q])
    (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (T : (Fin a → ι) → Prop) [DecidablePred T] :
    hitMass (rowWeight w) (fun x ↦ rowTypical E T x ∧ rowHits E V (shiftedRow A s x)) ≤
      peakMass w A (fun x ↦ if T x then maskWeight w x else 0) V := by
  have h : (fun x ↦ if T x then maskWeight w x else 0) =
      (fun x ↦ maskWeight w x * flag (T x)) := by
    funext x
    by_cases ht : T x <;> simp [flag, ht]
  rw [h]
  exact rowHits_mass_le_peakMass w hpos hsum A s E V T

end JSS
