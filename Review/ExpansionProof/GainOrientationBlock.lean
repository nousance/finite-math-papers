module

public import Review.ExpansionProof.GainOrientationSigma

@[expose] public section

/-!
# The exponential bias factor averaged over a single signed block

Average after exponentiation. Fixing one representative to be positive
does not change the answer because reversal negates the imbalance and
preserves its square.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Core Finset
open scoped Classical

/-- Single-block binomial factor in §18, with i negative labels. -/
def blockFactor (l : ℕ) (ξ : ℝ) : ℝ :=
  (∑ i ∈ range (l+1), (l.choose i : ℝ) *
    Real.exp (2*ξ*(((l:ℝ)-2*i)^2-l))) / 2^l

namespace Orientation

variable {α : Type} [Fintype α] [DecidableEq α]

def weight (ξ : ℝ) (x : α → Bool) : ℝ :=
  Real.exp (2*ξ*((∑ i, sign (x i))^2 - Fintype.card α))

private def signedSubsets (α : Type) [Fintype α] [DecidableEq α] :
    Finset α ≃ (α → Bool) where
  toFun s i := decide (i ∉ s)
  invFun x := univ.filter fun i => x i = false
  left_inv s := by ext i; simp
  right_inv x := by funext i; simp

private theorem sign_sum (s : Finset α) :
    ∑ i, sign (signedSubsets α s i) = (Fintype.card α : ℝ) - 2*s.card := by
  have h (i : α) : sign (signedSubsets α s i) = 1 - 2 * (if i ∈ s then 1 else 0 : ℝ) := by
    by_cases hi : i ∈ s <;>
      norm_num [signedSubsets, hi, sign, FiniteMath.Review.ExpansionGeometry.sign]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_ite_mem_eq, sum_const, card_univ,
    nsmul_eq_mul, mul_one]

theorem all_signs (α : Type) [Fintype α] [DecidableEq α] (ξ : ℝ) :
    (∑ x : α → Bool, weight ξ x) / (Fintype.card (α → Bool) : ℝ) =
      blockFactor (Fintype.card α) ξ := by
  rw [← (signedSubsets α).sum_comp, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, blockFactor]
  congr 1
  rw [← powerset_univ, sum_powerset, card_univ]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_card_nsmul (b := Real.exp
    (2*ξ*(((Fintype.card α:ℝ)-2*i)^2-Fintype.card α))), card_powersetCard,
    card_univ, nsmul_eq_mul]
  intro s hs
  rw [weight, sign_sum, (mem_powersetCard.mp hs).2]

abbrev Fixed (i : α) := {x : α → Bool // x i = true}

private def splitSign (i : α) : Bool × Fixed i ≃ (α → Bool) where
  toFun y j := if y.1 then y.2.val j else !(y.2.val j)
  invFun x := (x i, ⟨fun j => if x i then x j else !(x j), by cases h : x i <;> simp [h]⟩)
  left_inv := by
    rintro ⟨s, ⟨x, hx⟩⟩
    apply Prod.ext
    · cases s <;> simp [hx]
    · apply Subtype.ext
      funext j
      cases s <;> simp [hx]
  right_inv := by
    intro x
    funext j
    cases h : x i <;> simp [h]

theorem card_fixed (i : α) : 2 * Fintype.card (Fixed i) = 2^Fintype.card α := by
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun] using
    Fintype.card_congr (splitSign i)

omit [DecidableEq α] in
private theorem weight_split (i : α) (ξ : ℝ) (s : Bool) (x : Fixed i) :
    weight ξ (splitSign i (s, x)) = weight ξ x.val := by
  cases s
  · have h (j : α) : sign (splitSign i (false, x) j) = -sign (x.val j) := by
      change sign (!(x.val j)) = -sign (x.val j)
      cases x.val j <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
    simp only [weight, h, sum_neg_distrib, neg_sq]
  · rfl

theorem fixed_sign (i : α) (ξ : ℝ) :
    (∑ x : Fixed i, weight ξ x.val) / (Fintype.card (Fixed i) : ℝ) =
      blockFactor (Fintype.card α) ξ := by
  rw [← all_signs α ξ, ← (splitSign i).sum_comp, Fintype.sum_prod_type,
    ← Fintype.card_congr (splitSign i), Fintype.card_prod, Fintype.card_bool]
  simp only [weight_split, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end Orientation
end FiniteMath.Boundary.Expansion
end
