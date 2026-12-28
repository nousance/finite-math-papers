module

public import FiniteMath.LazyWalk.LazyBase
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The maximal atom of a lazy sum

Write a lazy step as the difference of two independent Bernoulli bits.
A linear image of the walk is then a difference of independent copies
of one finite law. Its zero atom dominates every translation by the
elementary quadratic inequality for the two lists of masses.
-/

noncomputable section
namespace LazyWalk
open Finset
open scoped Classical

private theorem shift_pair_sum {X G : Type} [Fintype X] [DecidableEq G]
    (w : X → ℝ) (f g : X → G) (S : Finset G) (hf : ∀ x, f x ∈ S) :
    (∑ x, ∑ y, w x * w y * (if f x = g y then 1 else 0)) =
      ∑ t ∈ S, (∑ x, if f x = t then w x else 0) *
        (∑ y, if g y = t then w y else 0) := by
  let M (t : G) := ∑ y, if g y = t then w y else 0
  calc
    _ = ∑ x, w x * M (f x) := by
      apply sum_congr rfl
      intro x _
      unfold M
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases he : f x = g y
      · simp [he]
      · simp [he, Ne.symm he]
    _ = ∑ x, ∑ t ∈ S, (if f x = t then w x else 0) * M t := by
      apply sum_congr rfl
      intro x _
      simp [ite_mul, hf x]
    _ = _ := by rw [sum_comm]; simp_rw [← sum_mul]; rfl

/-- An iid difference has maximal mass at zero. No finiteness assumption
on the ambient additive group is needed. -/
theorem iid_difference_le {X G : Type} [Fintype X] [AddCommGroup G] [DecidableEq G]
    (w : X → ℝ) (f : X → G) (b : G) :
    (∑ x, ∑ y, w x * w y * (if f x - f y = b then 1 else 0)) ≤
      ∑ x, ∑ y, w x * w y * (if f x - f y = 0 then 1 else 0) := by
  let g : X → G := fun x => b + f x
  let S := univ.image f ∪ univ.image g
  have hf (x : X) : f x ∈ S := mem_union_left _ (mem_image_of_mem f (mem_univ x))
  have hg (x : X) : g x ∈ S := mem_union_right _ (mem_image_of_mem g (mem_univ x))
  let M (t : G) : ℝ := ∑ x, if f x = t then w x else 0
  let N (t : G) : ℝ := ∑ x, if g x = t then w x else 0
  have he : (∑ t ∈ S, N t * N t) = ∑ t ∈ S, M t * M t := by
    unfold M N
    rw [← shift_pair_sum w g g S hg, ← shift_pair_sum w f f S hf]
    simp [g]
  have hab : (∑ t ∈ S, M t * N t) ≤ ∑ t ∈ S, M t * M t := by
    have hp : 0 ≤ ∑ t ∈ S, (M t - N t)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp_rw [sub_sq, sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at hp
    linarith
  simp_rw [sub_eq_zero, sub_eq_iff_eq_add]
  rw [shift_pair_sum w f g S hf, shift_pair_sum w f f S hf]
  exact hab

private theorem shift_push {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    [DecidableEq Y] (v : Y → ℝ) (w : X → ℝ) (f : X → Y)
    (h : ∀ y, v y = ∑ x, if f x = y then w x else 0)
    (g : (I → Y) → ℝ) :
    (∑ y : I → Y, (∏ i, v (y i)) * g y) =
      ∑ x : I → X, (∏ i, w (x i)) * g (f ∘ x) := by
  simp_rw [h, Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he (y : I → Y) : (∀ i ∈ univ, f (x i) = y i) ↔ f ∘ x = y := by
    simp [funext_iff]
  simp only [prod_ite_zero, he, ite_mul, zero_mul]
  simp

private def shift_bit (u : ℝ) (x : Bool) : ℝ := if x then u else 1-u

private def shift_step (z : Bool × Bool) : Step :=
  if z.1 = z.2 then none else some (if z.1 then 1 else 0)

private theorem shift_step_weight (u p : ℝ) (hu : u * (1-u) = p) (y : Step) :
    weight p y = ∑ z : Bool × Bool, if shift_step z = y then
      shift_bit u z.1 * shift_bit u z.2 else 0 := by
  have casesBit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  cases y with
  | none =>
    simp [Fintype.sum_prod_type, shift_bit, shift_step, weight]
    linarith
  | some x =>
    rcases casesBit x with rfl | rfl <;>
      simp [Fintype.sum_prod_type, shift_bit, shift_step, weight]
    all_goals linarith

private theorem shift_jump (x y : Bool) :
    (jump (shift_step (x,y)) : ℚ) =
      (if x then (1 : ℚ) else 0) - (if y then 1 else 0) := by
  have h0 : sign 0 = -1 := by decide
  have h1 : sign 1 = 1 := by decide
  cases x <;> cases y <;> simp [shift_step, jump, h0, h1]

private theorem shift_expand {I N : Type} [Fintype I] [DecidableEq (N → ℚ)]
    (u p : ℝ) (hu : u * (1-u) = p) (A : Matrix N I ℚ) (b : N → ℚ) :
    let W (x : I → Bool) := ∏ i, shift_bit u (x i)
    let F (x : I → Bool) := A.mulVec (fun i => if x i then 1 else 0)
    (∑ y : I → Step, (∏ i, weight p (y i)) *
      (if A.mulVec (fun i => (jump (y i) : ℚ)) = b then 1 else 0)) =
      ∑ x, ∑ y, W x * W y * (if F x - F y = b then 1 else 0) := by
  intro W F
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)
  rw [shift_push (weight p) (fun z => shift_bit u z.1 * shift_bit u z.2)
      shift_step (shift_step_weight u p hu), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ ?_
  intro z
  rw [prod_mul_distrib]
  have hev : (fun i => (jump ((shift_step ∘ z) i) : ℚ)) =
      (fun i => if (z i).1 then (1 : ℚ) else 0) -
        (fun i => if (z i).2 then (1 : ℚ) else 0) := by
    funext i
    exact shift_jump _ _
  rw [hev, Matrix.mulVec_sub]
  rfl

/-- The shift comparison holds on the whole Bernoulli-difference range. -/
theorem lazy_shift_quarter {I N : Type} [Fintype I] [Fintype N] {p : ℝ}
    (hle : p ≤ 1 / 4) (A : Matrix N I ℚ) (b : N → ℚ) :
    (∑ y : I → Step, (∏ i, weight p (y i)) *
      (if A.mulVec (fun i => (jump (y i) : ℚ)) = b then 1 else 0)) ≤ lazyMass p A := by
  let u := (1 - Real.sqrt (1 - 4*p))/2
  have hu : u * (1-u) = p := by
    unfold u
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - 4*p)]
  have hz : lazyMass p A = ∑ y : I → Step, (∏ i, weight p (y i)) *
      (if A.mulVec (fun i => (jump (y i) : ℚ)) = 0 then 1 else 0) := by
    unfold lazyMass
    apply sum_congr rfl
    intro y _
    split <;> simp_all
  rw [hz, shift_expand u p hu A b, shift_expand u p hu A 0]
  exact iid_difference_le _ _ _

/-- In the small-step regime the lazy sum is most concentrated at zero. -/
theorem lazy_shift_le {I N : Type} [Fintype I] [Fintype N] {p : ℝ}
    (hp : 0 ≤ p) (hle : p ≤ 1 / 128) (A : Matrix N I ℚ) (b : N → ℚ) :
    (∑ y : I → Step, (∏ i, weight p (y i)) *
      (if A.mulVec (fun i => (jump (y i) : ℚ)) = b then 1 else 0)) ≤ lazyMass p A :=
  lazy_shift_quarter ((le_add_of_nonneg_right hp).trans (by linarith only [hle])) A b

end LazyWalk
