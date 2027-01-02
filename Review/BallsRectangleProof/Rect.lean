module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The compatibility probability of a rectangle with two columns -/

noncomputable section
namespace BallsRect
open Finset
open scoped Classical

def A (r : ℕ) : Finset (Fin r → ℕ) := insert 0 (univ.image fun i => Pi.single i 1)
def Q (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => {0, 1}

def compatible {r a b : ℕ} (S T : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} : ℝ) / ((#S : ℝ) ^ a * (#T : ℝ) ^ b)

def P {a b : ℕ} (r : ℕ) (H : Finset (Fin a × Fin b)) : ℝ :=
  (compatible (A r) (Q r) H + compatible (Q r) (A r) H) / 2

def z (r j : ℕ) : ℝ :=
  1 / 2 * ((1 + 3 * r * (1 / 2) ^ j + r * (r - 1) * (1 / 4) ^ j) / (r + 1) ^ 2 +
    ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ j)

/-- Letters compatible with two given ones. -/
def both {r : ℕ} (S : Finset (Fin r → ℕ)) (y y' : Fin r → ℕ) : ℕ :=
  #{x ∈ S | x ⬝ᵥ y = 0 ∧ x ⬝ᵥ y' = 0}

lemma expose {r : ℕ} (S T : Finset (Fin r → ℕ)) (j : ℕ) :
    #{p ∈ Fintype.piFinset (fun _ : Fin j => S) ×ˢ Fintype.piFinset (fun _ : Fin 2 => T) |
      ∀ e ∈ (univ : Finset (Fin j × Fin 2)), p.1 e.1 ⬝ᵥ p.2 e.2 = 0} =
      ∑ y ∈ T, ∑ y' ∈ T, both S y y' ^ j := by
  rw [← sum_product (s := T) (t := T) (f := fun p => both S p.1 p.2 ^ j)]
  have e : {p ∈ Fintype.piFinset (fun _ : Fin j => S) ×ˢ Fintype.piFinset (fun _ : Fin 2 => T) |
      ∀ e ∈ (univ : Finset (Fin j × Fin 2)), p.1 e.1 ⬝ᵥ p.2 e.2 = 0} =
      (T ×ˢ T).biUnion fun q => (Fintype.piFinset fun _ : Fin j =>
        {x ∈ S | x ⬝ᵥ q.1 = 0 ∧ x ⬝ᵥ q.2 = 0}) ×ˢ {![q.1, q.2]} := by
    ext ⟨L, R⟩
    simp only [mem_filter, mem_product, Fintype.mem_piFinset, mem_univ, true_imp_iff, Prod.forall,
      Fin.forall_fin_two, mem_biUnion, mem_singleton, Prod.exists]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      refine ⟨R 0, R 1, ⟨h2, h3⟩, fun i => ⟨h1 i, h i⟩, ?_⟩
      funext c; fin_cases c <;> rfl
    · rintro ⟨y, y', ⟨h2, h3⟩, h, rfl⟩
      exact ⟨⟨fun i => (h i).1, h2, h3⟩, fun i => (h i).2⟩
  rw [e, card_biUnion]
  · refine sum_congr rfl fun q _ => ?_
    rw [card_product, card_singleton, mul_one, Fintype.card_piFinset_const]; rfl
  · intro q _ q' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p h1 h2
    have h1 := mem_singleton.mp (mem_product.mp h1).2
    have h2 := mem_singleton.mp (mem_product.mp h2).2
    rw [h1] at h2
    exact hne (Prod.ext (congrFun h2 0) (congrFun h2 1))

lemma compat_rect {r : ℕ} (S T : Finset (Fin r → ℕ)) (j : ℕ) :
    compatible S T (univ : Finset (Fin j × Fin 2)) =
      (∑ y ∈ T, ∑ y' ∈ T, ((both S y y' : ℝ) / #S) ^ j) / (#T : ℝ) ^ 2 := by
  unfold compatible
  rw [expose]
  push_cast
  rw [← div_div, sum_div]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun y' _ => by rw [div_pow]

lemma single_inj {r : ℕ} : Function.Injective fun i : Fin r => (Pi.single i 1 : Fin r → ℕ) := by
  intro i i' h
  by_contra hne
  have := congrFun h i
  simp [Pi.single_eq_of_ne hne] at this

lemma zero_notMem {r : ℕ} :
    (0 : Fin r → ℕ) ∉ univ.image fun i : Fin r => (Pi.single i 1 : Fin r → ℕ) := by
  simp only [mem_image, mem_univ, true_and, not_exists]
  intro i h
  have := congrFun h i
  simp at this

lemma card_A (r : ℕ) : #(A r) = r + 1 := by
  rw [A, card_insert_of_notMem zero_notMem, card_image_of_injective _ single_inj, card_univ,
    Fintype.card_fin]

lemma card_Q (r : ℕ) : #(Q r) = 2 ^ r := by
  rw [Q, Fintype.card_piFinset_const]; simp

lemma sum_A {r : ℕ} (f : (Fin r → ℕ) → ℝ) : ∑ y ∈ A r, f y = f 0 + ∑ i, f (Pi.single i 1) := by
  rw [A, sum_insert zero_notMem, sum_image fun _ _ _ _ h => single_inj h]

/-- Bit vectors vanishing on a set of coordinates. -/
lemma vanish {r : ℕ} (K : Finset (Fin r)) :
    #{x ∈ Q r | ∀ i ∈ K, x i = 0} = 2 ^ (r - #K) := by
  have : {x ∈ Q r | ∀ i ∈ K, x i = 0} =
      Fintype.piFinset fun i => if i ∈ K then ({0} : Finset ℕ) else {0, 1} := by
    ext x
    simp only [Q, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with h
      · simp [h2 i h]
      · exact h1 i
    · intro h
      refine ⟨fun i => ?_, fun i hi => by have := h i; rw [if_pos hi] at this; simpa using this⟩
      have := h i
      split_ifs at this with hi
      · simp at this; simp [this]
      · exact this
  rw [this, Fintype.card_piFinset]
  have e (i : Fin r) : #(if i ∈ K then ({0} : Finset ℕ) else {0, 1}) = if i ∈ K then 1 else 2 := by
    split_ifs <;> simp
  simp_rw [e]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
  simp

lemma both_Q {r : ℕ} (y y' : Fin r → ℕ) (K : Finset (Fin r))
    (h : ∀ x : Fin r → ℕ, (x ⬝ᵥ y = 0 ∧ x ⬝ᵥ y' = 0) ↔ ∀ i ∈ K, x i = 0) :
    ((both (Q r) y y' : ℝ) / #(Q r)) = (1 / 2) ^ #K := by
  unfold both
  rw [filter_congr fun x _ => h x, vanish, card_Q]
  have hK : #K ≤ r := by simpa using card_le_univ K
  push_cast
  rw [div_pow, one_pow, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.sub_add_cancel hK]

/-- Rows from the cube, columns from the simplex. -/
lemma cube_side (r j : ℕ) : compatible (Q r) (A r) (univ : Finset (Fin j × Fin 2)) =
    (1 + 3 * r * (1 / 2) ^ j + r * (r - 1) * (1 / 4) ^ j) / (r + 1) ^ 2 := by
  rw [compat_rect, card_A, sum_A]
  have d (x : Fin r → ℕ) (i : Fin r) : x ⬝ᵥ (Pi.single i 1 : Fin r → ℕ) = x i := by simp
  have e00 := both_Q (r := r) 0 0 ∅ (by simp)
  have e0 (i : Fin r) := both_Q (r := r) 0 (Pi.single i 1) {i} (fun x => by simp [d])
  have e1 (i : Fin r) := both_Q (r := r) (Pi.single i 1) 0 {i} (fun x => by simp [d])
  have e2 (i i' : Fin r) := both_Q (r := r) (Pi.single i 1) (Pi.single i' 1) {i, i'}
    (fun x => by simp [d])
  have e2' (i i' : Fin r) : ((both (Q r) (Pi.single i 1) (Pi.single i' 1) : ℝ) / #(Q r)) ^ j =
      (1 / 4) ^ j + if i = i' then (1 / 2 : ℝ) ^ j - (1 / 4) ^ j else 0 := by
    rw [e2]
    by_cases h : i = i'
    · subst h; simp
    · rw [card_pair h]; simp only [h, if_false, add_zero]; norm_num
  simp_rw [sum_A, e2', e00, e0, e1, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  simp only [card_empty, card_singleton, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Common zeros of two bit vectors. -/
def zeros {r : ℕ} (y y' : Fin r → ℕ) : Finset (Fin r) := {i | y i = 0 ∧ y' i = 0}

lemma both_A {r : ℕ} (y y' : Fin r → ℕ) : both (A r) y y' = 1 + #(zeros y y') := by
  unfold both
  have : {x ∈ A r | x ⬝ᵥ y = 0 ∧ x ⬝ᵥ y' = 0} =
      insert 0 ((zeros y y').image fun i => (Pi.single i 1 : Fin r → ℕ)) := by
    ext x
    simp only [A, zeros, mem_filter, mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨rfl | ⟨i, rfl⟩, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by simpa using h, rfl⟩
    · rintro (rfl | ⟨i, h, rfl⟩)
      · simp
      · exact ⟨Or.inr ⟨i, rfl⟩, by simpa using h⟩
  rw [this, card_insert_of_notMem, card_image_of_injective _ single_inj, add_comm]
  exact fun h => zero_notMem (image_subset_image (subset_univ _) h)

lemma zeros_count {r : ℕ} (K : Finset (Fin r)) :
    #{p ∈ Q r ×ˢ Q r | zeros p.1 p.2 = K} = 3 ^ (r - #K) := by
  have : #{p ∈ Q r ×ˢ Q r | zeros p.1 p.2 = K} = #(Fintype.piFinset fun i : Fin r =>
      if i ∈ K then ({(0, 0)} : Finset (ℕ × ℕ)) else {(0, 1), (1, 0), (1, 1)}) := by
    refine card_equiv (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => ℕ) (fun _ => ℕ)).symm ?_
    rintro ⟨y, y'⟩
    simp only [Q, mem_filter, mem_product, Fintype.mem_piFinset, zeros, Finset.ext_iff, mem_univ,
      true_and, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    rw [← forall_and, ← forall_and]
    refine forall_congr' fun i => ?_
    split_ifs with h <;> simp [h] <;> omega
  rw [this, Fintype.card_piFinset]
  have e (i : Fin r) : #(if i ∈ K then ({(0, 0)} : Finset (ℕ × ℕ)) else {(0, 1), (1, 0), (1, 1)}) =
      if i ∈ K then 1 else 3 := by
    split_ifs <;> rfl
  simp_rw [e]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
  simp

/-- Rows from the simplex, columns from the cube. -/
lemma simplex_side (r j : ℕ) : compatible (A r) (Q r) (univ : Finset (Fin j × Fin 2)) =
    ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ j := by
  rw [compat_rect, card_Q, card_A, ← sum_product (s := Q r) (t := Q r)
    (f := fun p => ((both (A r) p.1 p.2 : ℝ) / (r + 1 : ℕ)) ^ j)]
  have h1 : ∑ p ∈ Q r ×ˢ Q r, ((both (A r) p.1 p.2 : ℝ) / (r + 1 : ℕ)) ^ j =
      ∑ K ∈ (univ : Finset (Fin r)).powerset, (3 : ℝ) ^ (r - #K) * ((1 + #K) / (r + 1)) ^ j := by
    rw [← sum_fiberwise_of_maps_to (s := Q r ×ˢ Q r) (t := (univ : Finset (Fin r)).powerset)
      (g := fun p => zeros p.1 p.2) (fun p _ => mem_powerset.mpr (subset_univ _))]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_congr rfl fun p hp => by rw [both_A, (mem_filter.mp hp).2], sum_const, zeros_count,
      nsmul_eq_mul]
    push_cast; rfl
  rw [h1, sum_powerset_apply_card (fun k : ℕ => (3 : ℝ) ^ (r - k) * ((1 + k) / (r + 1)) ^ j),
    card_univ, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := by rw [mem_range] at hk; omega
  rw [nsmul_eq_mul]
  push_cast
  have : ((2 : ℝ) ^ r) ^ 2 = 4 ^ k * 4 ^ (r - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk', ← pow_mul, mul_comm r 2, pow_mul]; norm_num
  rw [this, div_pow 1 4, div_pow 3 4, one_pow]
  field_simp

theorem rect_value (r j : ℕ) : P r (univ : Finset (Fin j × Fin 2)) = z r j := by
  rw [P, simplex_side, cube_side, z]; ring

theorem z_anti {r : ℕ} (hr : 1 ≤ r) : StrictAnti (z r) := by
  refine strictAnti_nat_of_succ_lt fun j => ?_
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (1 + 3 * r * (1 / 2 : ℝ) ^ (j + 1) + r * (r - 1) * (1 / 4) ^ (j + 1)) / (r + 1) ^ 2 <
      (1 + 3 * r * (1 / 2 : ℝ) ^ j + r * (r - 1) * (1 / 4) ^ j) / (r + 1) ^ 2 := by
    have a1 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    have a2 : (0 : ℝ) < (1 / 4) ^ j := by positivity
    have a3 : 0 ≤ (r : ℝ) * (r - 1) * (1 / 4) ^ j :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) a2.le
    have a4 : 0 < (r : ℝ) * (1 / 2) ^ j := by positivity
    have : (0 : ℝ) < (r + 1) ^ 2 := by positivity
    rw [div_lt_div_iff_of_pos_right this, pow_succ, pow_succ]
    linarith
  have h2 : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ (j + 1) ≤ ∑ k ∈ range (r + 1),
      (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) * ((1 + k) / (r + 1)) ^ j := by
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_of_le_one (by positivity) ?_ (Nat.le_succ j)
    rw [div_le_one (by positivity)]
    have : (k : ℝ) ≤ r := by rw [mem_range] at hk; exact_mod_cast (by omega : k ≤ r)
    linarith
  unfold z
  linarith

/-- Factorial moments of the binomial law with parameter 1/4. -/
lemma moment0 (r : ℕ) : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) = 1 := by
  have := (add_pow (1 / 4 : ℝ) (3 / 4) r).symm
  rw [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, one_pow] at this
  exact (sum_congr rfl fun k _ => by ring).trans this

lemma moment_step (r : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (r + 2), ((r + 1).choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r + 1 - k) * (k * f k) =
      (r + 1) / 4 * ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
        f (k + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have : ((r + 1).choose (k + 1) : ℝ) * (k + 1) = (r + 1) * r.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq r k).symm
  rw [Nat.add_sub_add_right, pow_succ]
  push_cast
  linear_combination (1 / 4) ^ k * (1 / 4) * (3 / 4) ^ (r - k) * f (k + 1) * this

lemma moment1 (r : ℕ) : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
    k = r / 4 := by
  rcases r with _ | r
  · simp
  · have := moment_step r (fun _ => 1)
    simp only [mul_one] at this
    rw [this, moment0]; push_cast; ring

lemma moment2 (r : ℕ) : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
    (k * k) = r / 4 + r * (r - 1) / 16 := by
  rcases r with _ | r
  · simp
  · have := moment_step r (fun k => k)
    rw [this]
    push_cast
    simp_rw [mul_add, sum_add_distrib, mul_one]
    rw [moment0, moment1]; ring

theorem z_two (r : ℕ) : z r 2 = (r ^ 2 + 11 * r + 16) / (16 * (r + 1) ^ 2) := by
  have h : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ 2 = (1 + 2 * ((r : ℝ) / 4) + ((r : ℝ) / 4 + r * (r - 1) / 16)) / ((r : ℝ) + 1) ^ 2 := by
    have e (k : ℕ) : (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
        ((1 + k) / (r + 1)) ^ 2 = ((r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) +
          2 * ((r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) * k) +
          (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) * (k * k)) / ((r : ℝ) + 1) ^ 2 := by
      rw [div_pow]; field_simp; ring
    simp_rw [e]
    rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, moment0, moment1, moment2]
  unfold z
  rw [h]; field_simp; ring

end BallsRect
