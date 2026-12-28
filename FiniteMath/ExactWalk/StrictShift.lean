module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Strict maximality at zero for a lazy sum

A lazy sum at or below the quarter threshold is the difference of
independent copies of one random vector. If a translation preserved
the maximal mass, the two finite lists of masses would agree at every
point. This would preserve the first moment in every coordinate.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

section Difference

variable {X G : Type} [Fintype X] [DecidableEq G]

private def fiberWeight (w : X → ℝ) (f : X → G) (t : G) : ℝ :=
  ∑ x, if f x = t then w x else 0

private theorem fiber_moment (w : X → ℝ) (f : X → G)
    (S : Finset G) (hf : ∀ x, f x ∈ S) (φ : G → ℝ) :
    (∑ t ∈ S, fiberWeight w f t * φ t) = ∑ x, w x * φ (f x) := by
  simp only [fiberWeight, sum_mul]
  rw [sum_comm]
  simp [ite_mul, hf]

private theorem fiber_product (w : X → ℝ) (f g : X → G)
    (S : Finset G) (hf : ∀ x, f x ∈ S) :
    (∑ x, ∑ y, w x * w y * (if f x = g y then 1 else 0)) =
      ∑ t ∈ S, fiberWeight w f t * fiberWeight w g t := by
  rw [fiber_moment w f S hf]
  apply sum_congr rfl
  intro x _
  rw [fiberWeight, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases he : f x = g y
  · simp [he]
  · simp [he, Ne.symm he]

/-- A finite difference law of total weight one is strictly maximal at
zero against any shift detected by an additive real-valued functional. -/
theorem strict_difference [AddCommGroup G] (w : X → ℝ) (hw : ∑ x, w x = 1)
    (f : X → G) (b : G) (φ : G → ℝ) (hφ : ∀ t, φ (b + t) = φ b + φ t)
    (hb : φ b ≠ 0) :
    (∑ x, ∑ y, w x * w y * (if f x - f y = b then 1 else 0)) <
      ∑ x, ∑ y, w x * w y * (if f x - f y = 0 then 1 else 0) := by
  let g := fun x => b + f x
  let S := univ.image f ∪ univ.image g
  have hf (x : X) : f x ∈ S := mem_union_left _ (mem_image_of_mem f (mem_univ x))
  have hg (x : X) : g x ∈ S := mem_union_right _ (mem_image_of_mem g (mem_univ x))
  let M := fiberWeight w f
  let N := fiberWeight w g
  have hd : ∃ t ∈ S, M t ≠ N t := by
    by_contra! he
    have h : (∑ x, w x * φ (f x)) = ∑ x, w x * φ (g x) := by
      rw [← fiber_moment w f S hf, ← fiber_moment w g S hg]
      exact sum_congr rfl fun t ht => congrArg (· * φ t) (he t ht)
    simp_rw [g, hφ, mul_add, sum_add_distrib, ← sum_mul, hw, one_mul] at h
    exact hb (by linarith)
  have he : (∑ t ∈ S, N t * N t) = ∑ t ∈ S, M t * M t := by
    unfold M N
    rw [← fiber_product w g g S hg, ← fiber_product w f f S hf]
    simp [g]
  have hpos : 0 < ∑ t ∈ S, (M t - N t)^2 := by
    obtain ⟨t, ht, hne⟩ := hd
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  simp_rw [sub_sq, sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at hpos
  simp_rw [sub_eq_zero, sub_eq_iff_eq_add]
  rw [fiber_product w f g S hf, fiber_product w f f S hf]
  change (∑ t ∈ S, M t * N t) < ∑ t ∈ S, M t * M t
  linarith only [he, hpos]

end Difference

section Bernoulli

variable {I N : Type} [Fintype I] [Fintype N]

private def prob (u : ℝ) (x : Bool) : ℝ := if x then u else 1 - u

private def bits (x : I → Bool) : I → ℚ := fun i => if x i then 1 else 0

private def stepOfPair (z : Bool × Bool) : Step :=
  if z.1 = z.2 then none else some (if z.1 then 1 else 0)

private theorem stepOfPair_weight {u p : ℝ} (hu : u * (1-u) = p) (y : Step) :
    weight p y = ∑ z : Bool × Bool, if stepOfPair z = y then prob u z.1 * prob u z.2 else 0 := by
  have h : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  cases y with
  | none =>
    simp [Fintype.sum_prod_type, prob, stepOfPair, weight]
    linarith
  | some x =>
    rcases h x with rfl | rfl <;>
      simp [Fintype.sum_prod_type, prob, stepOfPair, weight] <;> linarith

private theorem stepOfPair_jump (x y : Bool) :
    (jump (stepOfPair (x,y)) : ℚ) =
      (if x then (1 : ℚ) else 0) - (if y then 1 else 0) := by
  have h0 : sign 0 = -1 := by decide
  have h1 : sign 1 = 1 := by decide
  cases x <;> cases y <;> simp [stepOfPair, jump, h0, h1]

private theorem prob_sum (u : ℝ) :
    (∑ x : I → Bool, ∏ i, prob u (x i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [prob]

private theorem difference_formula {u p : ℝ} (hu : u * (1-u) = p)
    (F : (I → ℚ) → ℝ) :
    let W (x : I → Bool) := ∏ i, prob u (x i)
    (∑ y : I → Step, (∏ i, weight p (y i)) * F (fun i => (jump (y i) : ℚ))) =
      ∑ x, ∑ y, W x * W y * F (bits x - bits y) := by
  intro W
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)
  calc
    _ = ∑ z : I → Bool × Bool, (∏ i, prob u (z i).1 * prob u (z i).2) *
          F (fun i => (jump (stepOfPair (z i)) : ℚ)) := by
      simp_rw [stepOfPair_weight hu, Fintype.prod_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      have he (y : I → Step) : (∀ i ∈ univ, stepOfPair (z i) = y i) ↔ stepOfPair ∘ z = y :=
        by simp [funext_iff]
      simp only [prod_ite_zero, he, ite_mul, zero_mul]
      simp
    _ = _ := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ ?_
      intro z
      rw [prod_mul_distrib]
      simp_rw [stepOfPair_jump (z _).1 (z _).2]
      rfl

private theorem bernoulli_parameter {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1/4) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, u * (1-u) = p := by
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - 4*p)
  have hnn := Real.sqrt_nonneg (1 - 4*p)
  refine ⟨(1 - Real.sqrt (1 - 4*p))/2, ⟨?_, ?_⟩, ?_⟩ <;> nlinarith

/-- For every admissible lazy parameter through one quarter, the origin
is the unique most likely target in a rational linear image. -/
theorem strict_shift {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1/4)
    (A : Matrix N I ℚ) (b : N → ℚ) (hb : b ≠ 0) :
    (∑ y : I → Step, (∏ i, weight p (y i)) *
      (if A.mulVec (fun i => (jump (y i) : ℚ)) = b then 1 else 0)) < lazyMass p A := by
  obtain ⟨u, _, hu⟩ := bernoulli_parameter hp hle
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  let φ := fun z : N → ℚ => (z j : ℝ)
  have hφ (z : N → ℚ) : φ (b + z) = φ b + φ z := by simp [φ]
  have hbj : φ b ≠ 0 := by
    unfold φ
    exact_mod_cast hj
  let F := fun x : I → Bool => A.mulVec (bits x)
  have ht := strict_difference _ (prob_sum (I := I) u) F b φ hφ hbj
  let G := fun (a : N → ℚ) (z : I → ℚ) => if A.mulVec z = a then (1 : ℝ) else 0
  have hz : lazyMass p A =
      ∑ y : I → Step, (∏ i, weight p (y i)) * G 0 (fun i => (jump (y i) : ℚ)) := by
    unfold lazyMass G
    apply sum_congr rfl
    intro y _
    split <;> simp_all
  rw [hz, difference_formula hu (G 0)]
  change (∑ y : I → Step, (∏ i, weight p (y i)) * G b (fun i => (jump (y i) : ℚ))) < _
  rw [difference_formula hu (G b)]
  simpa only [G, F, Matrix.mulVec_sub] using ht

end Bernoulli

end LazyWalk.Exact
