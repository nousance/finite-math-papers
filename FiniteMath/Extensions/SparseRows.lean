module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
An alternative proof of the upper bound in Fixed corank, Section 3.
Paper 2, Section 4, proves the subspace lemma for the reduced law,
including a strict gap formalised in FiniteMath.LawSteps.strict_gap.
Here the weak bound on linear graphs works over any field.

For a finitely supported mass p, independent input coordinates, and
k specified output values, assume each output is injective in at least
one input when all the others are held fixed. This includes every
nonzero linear form over a field. The outputs may depend on exactly
the same inputs. The argument uses no independence of the outputs.
-/

namespace SparseRows

open Finset

noncomputable section

theorem young (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ((n : ℝ)+1) * (a * b^n) ≤ a^(n+1) + (n : ℝ)*b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := mul_nonneg (mul_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)
      (pow_nonneg hb n)) (sq_nonneg (a-b))
    simp only [pow_succ] at ih ⊢
    have k := mul_le_mul_of_nonneg_left ih ha
    ring_nf at k h ⊢
    linarith only [k, h]

variable {α ι δ : Type*}

def moment (S : Finset α) (p : α → ℝ) (s : ℕ) : ℝ :=
  ∑ x ∈ S, p x ^ (s+1)

/-- The part of an injective image lying outside the support contributes zero. -/
theorem slice_bound (S : Finset α) (p : α → ℝ) (nn : ∀ x, 0 ≤ p x)
    (off : ∀ x, x ∉ S → p x = 0) (f : S → α)
    (inj : Function.Injective f) (s : ℕ) :
    ∑ x : S, p x * p (f x)^s ≤ moment S p s := by
  classical
  have hu : ∑ x : S, p x ^ (s+1) = moment S p s := by
    rw [univ_eq_attach]
    exact sum_attach S (fun a => p a ^ (s+1))
  have hv : ∑ x : S, p (f x) ^ (s+1) ≤ moment S p s := by
    have key : ∑ x ∈ univ.image f ∪ S, p x ^ (s+1) = moment S p s := by
      symm
      apply sum_subset subset_union_right
      intro i _ hi
      simp [off i hi]
    rw [← key, ← sum_image (s := univ) (f := fun a => p a ^ (s+1)) inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun x _ _ => pow_nonneg (nn x) _)
  have hz := sum_le_sum (s := univ) fun x (_ : x ∈ univ) =>
    young (p (x : S)) (p (f x)) (nn _) (nn _) s
  rw [← mul_sum, sum_add_distrib, ← mul_sum, hu] at hz
  apply le_of_mul_le_mul_left _ (show 0 < (s : ℝ)+1 by positivity)
  linarith only [hz, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg s : (0:ℝ) ≤ s)]

theorem product_ineq [Fintype ι] [Nonempty ι] (z : ι → ℝ) (nn : ∀ i, 0 ≤ z i) :
    (Fintype.card ι : ℝ) * (∏ i, z i) ≤ ∑ i, z i ^ Fintype.card ι := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have key := Real.geom_mean_le_arith_mean univ (fun _ => (1:ℝ))
    (fun i => z i ^ Fintype.card ι) (by simp) (by simpa using hc)
    (fun i _ => pow_nonneg (nn i) _)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one,
    prod_pow] at key
  rw [Real.pow_rpow_inv_natCast (prod_nonneg (fun i _ => nn i))
    Fintype.card_pos.ne'] at key
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp key

variable [Fintype δ] [DecidableEq δ]

def mass {β : Type*} (q : β → ℝ) (z : δ → β) : ℝ :=
  ∏ j, q (z j)

theorem total {β : Type*} [Fintype β] (q : β → ℝ) (hp : ∑ a, q a = 1) :
    ∑ z : δ → β, mass q z = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : δ => β) (fun _ x => q x)]
  simp [hp]

def swapSeed {β : Type*} (j : δ) : ((δ → β) × β) ≃ ((δ → β) × β) where
  toFun x := (Function.update x.1 j x.2, x.1 j)
  invFun x := (Function.update x.1 j x.2, x.1 j)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem resample {β : Type*} [Fintype β] (q : β → ℝ) (hp : ∑ a, q a = 1)
    (j : δ) (u : (δ → β) → ℝ) :
    ∑ z, mass q z * u z =
      ∑ z, mass q z * ∑ a, q a * u (Function.update z j a) := by
  let F : ((δ → β) × β) → ℝ := fun x => mass q x.1 * (q x.2 * u x.1)
  let G : ((δ → β) × β) → ℝ :=
    fun x => mass q x.1 * (q x.2 * u (Function.update x.1 j x.2))
  have h : ∑ x, G x = ∑ x, F x := by
    apply Fintype.sum_equiv (swapSeed j)
    rintro ⟨z,a⟩
    dsimp only [G, F, swapSeed, Equiv.coe_fn_mk]
    have e :
        mass q (Function.update z j a) * q (z j) = mass q z * q a := by
      unfold mass
      rw [← prod_erase_mul _ _ (mem_univ j),
          ← prod_erase_mul _ (fun i => q (z i)) (mem_univ j)]
      rw [Function.update_self]
      have r : (∏ i ∈ univ.erase j, q (Function.update z j a i)) =
          ∏ i ∈ univ.erase j, q (z i) := by
        refine prod_congr rfl (fun i hi => ?_)
        rw [Function.update_of_ne (mem_erase.mp hi).1]
      rw [r]
      ring
    rw [← mul_assoc, ← mul_assoc, e]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [G, F, ← mul_sum, ← sum_mul, hp, one_mul] at h
  exact h.symm

variable {K : Type*}

/-- A single output moment over the entire product sample space. -/
theorem form_bound (S : Finset K) (p : K → ℝ) (nn : ∀ x, 0 ≤ p x)
    (off : ∀ x, x ∉ S → p x = 0) (norm : ∑ a : S, p a = 1)
    (j : δ) (f : (δ → S) → K)
    (inj : ∀ z : δ → S, Function.Injective (fun a : S => f (Function.update z j a)))
    (s : ℕ) :
    ∑ z : δ → S, mass (fun a : S => p a) z * p (f z)^s ≤ moment S p s := by
  let q : S → ℝ := fun a => p a
  change (∑ z : δ → S, mass q z * p (f z)^s) ≤ _
  rw [resample q norm j (fun z => p (f z)^s)]
  calc
    _ ≤ ∑ z : δ → S, mass q z * moment S p s := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ?_
      · exact slice_bound S p nn off _ (inj z) s
      · exact prod_nonneg (fun i _ => nn (z i))
    _ = _ := by rw [← sum_mul, total q norm, one_mul]

variable [Fintype ι] [Nonempty ι]

/-- Deterministic reduction of the joint bound to the individual moments. -/
theorem joint_from_moments (S : Finset K) (p : K → ℝ) (nn : ∀ x, 0 ≤ p x)
    (f : ι → (δ → S) → K) (u : ℝ)
    (h : ∀ i, ∑ z : δ → S, mass (fun a : S => p a) z *
      p (f i z) ^ Fintype.card ι ≤ u) :
    ∑ z : δ → S, mass (fun a : S => p a) z * ∏ i, p (f i z) ≤ u := by
  let q : S → ℝ := fun a => p a
  let s := Fintype.card ι
  have hs : 0 < (s:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sum]
  calc
    _ ≤ ∑ z : δ → S, ∑ i, mass q z * p (f i z)^s := by
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (product_ineq (fun i => p (f i z)) (fun i => nn _))
        (prod_nonneg (fun i _ => nn (z i)))
    _ = ∑ i, ∑ z : δ → S, mass q z * p (f i z)^s := sum_comm
    _ ≤ ∑ _i : ι, u := sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- All s nonzero forms together contribute at most M_(s+1). -/
theorem joint_bound (S : Finset K) (p : K → ℝ)
    (nn : ∀ x, 0 ≤ p x) (off : ∀ x, x ∉ S → p x = 0)
    (norm : ∑ a : S, p a = 1) (f : ι → (δ → S) → K) (input : ι → δ)
    (inj : ∀ i, ∀ z : δ → S,
      Function.Injective (fun a : S => f i (Function.update z (input i) a))) :
    ∑ z : δ → S, mass (fun a : S => p a) z * ∏ i, p (f i z) ≤
      moment S p (Fintype.card ι) := by
  exact joint_from_moments S p nn f _ (fun i =>
    form_bound S p nn off norm (input i) (f i) (inj i) _)

variable [Field K]

/-- In a resampled coordinate only the term with that index changes. -/
theorem linear_slice (S : Finset K) (c : δ → K) (z : δ → S) (j : δ) (hj : c j ≠ 0) :
    Function.Injective fun a : S =>
      ∑ t, c t * (Function.update z j a t : K) := by
  have e (a : S) :
      (∑ t, c t * (Function.update z j a t : K)) =
      (∑ t ∈ univ.erase j, c t * (z t : K)) + c j * (a : K) := by
    rw [← sum_erase_add _ _ (mem_univ j), Function.update_self]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  intro a b h
  dsimp only at h
  rw [e, e] at h
  exact Subtype.ext (mul_left_cancel₀ hj (add_left_cancel h))

/-- Arbitrarily overlapping linear forms, including zero forms. For iid
inputs and independent output coordinates this sum is the probability of
the entire graph. The right side is the maximum of the two row rates. -/
theorem linear_bound (S : Finset K) (p : K → ℝ) (nn : ∀ x, 0 ≤ p x)
    (off : ∀ x, x ∉ S → p x = 0) (norm : ∑ a : S, p a = 1)
    (c : ι → δ → K) :
    ∑ z : δ → S, mass (fun a : S => p a) z *
      ∏ i, p (∑ j, c i j * (z j : K)) ≤
        max (p 0 ^ Fintype.card ι) (moment S p (Fintype.card ι)) := by
  refine joint_from_moments S p nn (fun i z => ∑ j, c i j * (z j : K)) _ ?_
  intro i
  by_cases h : ∃ j, c i j ≠ 0
  · obtain ⟨j,hj⟩ := h
    exact le_max_of_le_right (form_bound S p nn off norm j
      (fun z => ∑ t, c i t * (z t : K)) (fun z => linear_slice S (c i) z j hj) _)
  · push Not at h
    apply le_max_of_le_left
    simp only [h, zero_mul, sum_const_zero]
    rw [← sum_mul, total _ norm, one_mul]

end
end SparseRows
