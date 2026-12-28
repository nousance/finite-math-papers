module

public import FiniteMath.LazyWalkMerge.LazyMergeSigns
public import FiniteMath.Shift.Shift

@[expose] public section

/-!
# Comparing lazy masses before and after merging

Force the two selected steps to be equal or opposite. The retained step
then carries squared weights. Comparing the residual target probabilities
with the zero target pays for the change back to the original lazy weights.
-/

noncomputable section
namespace LazyWalk
open Finset
open scoped Classical

/-- Probability that two independent lazy steps agree, or equivalently
that they are opposite. -/
def mergeAlpha (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

theorem mergeAlpha_pos (p : ℝ) : 0 < mergeAlpha p := by
  unfold mergeAlpha
  nlinarith [sq_nonneg (3*p-1)]

namespace Merge

variable {I R N : Type} {p : ℝ}

theorem step_nonneg (hp : 0 ≤ p) (hle : p ≤ 1 / 4) (t : Step) : 0 ≤ weight p t := by
  cases t <;> simp [weight] <;> linarith

theorem mass_nonneg [Fintype I] (hp : 0 ≤ p) (hle : p ≤ 1 / 4) (A : Matrix N I ℚ) :
    0 ≤ lazyMass p A :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => step_nonneg hp hle _)
    (by split <;> norm_num)

/-- Allow the merged step to carry its own weights. -/
def tilted [Fintype R] (p : ℝ) (C : Matrix N (Option R) ℚ) (w : Step → ℝ) : ℝ :=
  ∑ x : Option R → Step, w (x none) * (∏ r, weight p (x (some r))) *
    (if C.mulVec (fun j => (jump (x j) : ℚ)) = 0 then 1 else 0)

theorem tilted_weight [Fintype R] (p : ℝ) (C : Matrix N (Option R) ℚ) :
    tilted p C (weight p) = lazyMass p C := by
  unfold tilted lazyMass
  refine sum_congr (by ext; simp) ?_
  intro x _
  rw [Fintype.prod_option]

/-- Lazy mass at a shifted target. -/
def shifted [Fintype R] (p : ℝ) (C : Matrix N R ℚ) (b : N → ℚ) : ℝ :=
  ∑ y : R → Step, (∏ i, weight p (y i)) *
    (if C.mulVec (fun i => (jump (y i) : ℚ)) = b then 1 else 0)

theorem shifted_le [Fintype R] [Fintype N] (hle : p ≤ 1 / 4)
    (C : Matrix N R ℚ) (b : N → ℚ) :
    shifted p C b ≤ lazyMass p C := by
  refine le_trans (le_of_eq ?_) (lazy_shift_quarter hle C b)
  apply sum_congr rfl
  intro x _
  split <;> simp_all

/-- Separate the contribution of the merged step from the residual walk. -/
theorem tilted_expand [Fintype R] (p : ℝ) (A : Matrix N I ℚ)
    (e : Order I R) (s : ℚ) (w : Step → ℝ) :
    tilted p (combine A e s) w =
      ∑ t : Step, w t * shifted p (residual A e)
        (-((jump t : ℚ) • (combine A e s).col none)) := by
  let d : (Option R → Step) ≃ Step × (R → Step) := Equiv.piOptionEquivProd
  unfold tilted shifted
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv d _ _ ?_
  intro x
  have h (u v : N → ℚ) : u + v = 0 ↔ v = -u := by rw [add_comm, add_eq_zero_iff_eq_neg]
  rw [combine_apply, h, mul_assoc]
  rfl

private lemma mapped_jump (same : Bool) (t : Step) :
    (jump (Option.map (mate same) t) : ℚ) = direction same * jump t := by
  cases t <;> simp [jump, mate_sign]

private lemma mapped_weight (same : Bool) (p : ℝ) (t : Step) :
    weight p (Option.map (mate same) t) = weight p t := by
  cases t <;> rfl

variable [Fintype R] [Fintype I]

/-- Restricting to the prescribed pair relation retains exactly the
merged return with squared weights on the merged coordinate. -/
theorem tilted_square_le (hp : 0 ≤ p) (hle : p ≤ 1 / 4)
    (A : Matrix N I ℚ) (e : Order I R) (same : Bool) :
    tilted p (combine A e (direction same)) (fun t => (weight p t)^2) ≤
      lazyMass p A := by
  let embed (x : Option R → Step) :=
    assemble e (x, Option.map (mate same) (x none))
  have hi : Function.Injective embed :=
    fun _ _ h => congrArg Prod.fst ((assemble e).injective h)
  let f (y : I → Step) := (∏ i, weight p (y i)) *
    if A.mulVec (fun i => (jump (y i) : ℚ)) = 0 then 1 else 0
  have hf (y : I → Step) : 0 ≤ f y :=
    mul_nonneg (prod_nonneg fun _ _ => step_nonneg hp hle _) (by split <;> norm_num)
  calc
    _ = ∑ x, f (embed x) := by
      apply sum_congr rfl
      intro x _
      have hs : A.mulVec (fun i => (jump (embed x i) : ℚ)) =
          (combine A e (direction same)).mulVec (fun j => (jump (x j) : ℚ)) := by
        rw [on_slice A e (direction same) _ (by simp [embed, mapped_jump])]
        simp [embed]
      unfold f
      rw [hs, ← e.prod_comp (fun i => weight p (embed x i))]
      simp only [Fintype.prod_option, embed, assemble_none, assemble_some,
        mapped_weight, sq, mul_assoc]
    _ = ∑ y ∈ univ.image embed, f y := (sum_image hi.injOn).symm
    _ ≤ ∑ y, f y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hf y

private lemma bit_sum (f : Bit → ℝ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-- The difference is p(1−2p)(1−3p) times the total deficit of the
two shifted probabilities from the zero probability. -/
private lemma square_cost (hp : 0 ≤ p) (hle : p ≤ 1 / 4)
    (f : Step → ℝ) (hf : ∀ t, f t ≤ f none) :
    mergeAlpha p * (∑ t, weight p t * f t) ≤ ∑ t, (weight p t)^2 * f t := by
  have h : 0 ≤ p * (1 - 2*p) * (1 - 3*p) :=
    mul_nonneg (mul_nonneg hp (by linarith)) (by linarith)
  have hd : 0 ≤ 2 * f none - (f (some 0) + f (some 1)) := by
    linarith [hf (some 0), hf (some 1)]
  simp only [Step, Fintype.sum_option, bit_sum, weight, mergeAlpha]
  linarith only [mul_nonneg h hd]

/-- The lazy merge costs at most one factor of the pair agreement mass.
This step works throughout the Bernoulli-difference interval. -/
theorem lazy_combine [Fintype N] (hp : 0 ≤ p) (hle : p ≤ 1 / 4)
    (A : Matrix N I ℚ) (e : Order I R) (same : Bool) :
    mergeAlpha p * lazyMass p (combine A e (direction same)) ≤ lazyMass p A := by
  apply le_trans _ (tilted_square_le hp hle A e same)
  rw [← tilted_weight, tilted_expand, tilted_expand]
  refine square_cost hp hle (fun t => shifted p (residual A e)
    (-((jump t : ℚ) • (combine A e (direction same)).col none))) ?_
  intro t
  simp only [jump, Int.cast_zero, zero_smul, neg_zero]
  exact shifted_le hle _ _

end Merge
end LazyWalk
