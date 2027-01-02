module

public import Review.BallsNormalProof.Tables

@[expose] public section

/-! # Covariances of the field, and the linear part of the score -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory ProbabilityTheory
open BallsStrip (Table Regular tables)
open scoped Classical

lemma gauss_id : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
lemma gauss_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
  simpa using h

lemma int_id : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl
lemma int_sq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq

section
variable {F : Type} [Fintype F]

lemma pair_prod (x y : F) : (fun ξ : F → ℝ => ξ x * ξ y) = fun ξ => ∏ i, (if i = x then (if i = y then fun t : ℝ => t ^ 2 else fun t => t)
    else (if i = y then fun t => t else fun _ => 1)) (ξ i) := by
  funext ξ
  by_cases h : x = y
  · subst h
    rw [prod_eq_single x]
    · simp; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  · rw [← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm h, mem_univ y⟩), prod_eq_one]
    · simp [h, Ne.symm h]
    · intro i hi
      have h1 := ne_of_mem_erase hi
      have h2 := ne_of_mem_erase (mem_of_mem_erase hi)
      simp [h1, h2]

lemma pair_int (x y : F) : Integrable (fun ξ : F → ℝ => ξ x * ξ y) (gauss F) := by
  rw [pair_prod]
  unfold gauss
  refine Integrable.fintype_prod (f := fun i => if i = x then (if i = y then fun t : ℝ => t ^ 2 else fun t => t)
    else (if i = y then fun t => t else fun _ => 1)) fun i => ?_
  split_ifs
  exacts [int_sq, int_id, int_id, integrable_const _]

lemma pair_mean (x y : F) : ∫ ξ, ξ x * ξ y ∂(gauss F) = if x = y then 1 else 0 := by
  rw [pair_prod]
  unfold gauss
  rw [integral_fintype_prod_eq_prod (f := fun i => if i = x then (if i = y then fun t : ℝ => t ^ 2 else fun t => t)
    else (if i = y then fun t => t else fun _ => 1))]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, prod_eq_single x]
    · simp [gauss_sq]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg h]
    refine prod_eq_zero (mem_univ x) ?_
    simp [h, gauss_id]
end

variable {h : ℕ} {p : ℝ} {f : ℕ → ℝ}

/-- The covariance of two scores: zero on opposite sides, and on one side a function of the number
of common lines. -/
theorem covariance {n : ℕ} (I J : Bool × Finset (Fin n)) :
    ∫ ξ, field h p f ξ I * field h p f ξ J ∂(gauss (Bool × Finset (Fin n))) =
      if I.1 = J.1 then ∑ j ∈ Icc 2 #(I.2 ∩ J.2), (#(I.2 ∩ J.2)).choose j * coef h p (res h p f) j ^ 2 else 0 := by
  unfold field
  simp only [sum_mul_sum]
  have e : ∀ (A B : Finset (Fin n)) (ξ : Bool × Finset (Fin n) → ℝ), coef h p (res h p f) #A * ξ (I.1, A) * (coef h p (res h p f) #B * ξ (J.1, B)) =
      (coef h p (res h p f) #A * coef h p (res h p f) #B) * (ξ (I.1, A) * ξ (J.1, B)) := fun A B ξ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun A _ => integrable_finsetSum _ fun B _ => (pair_int _ _).const_mul _]
  have e2 : ∀ A : Finset (Fin n), ∫ ξ, ∑ B ∈ J.2.powerset with 2 ≤ #B,
      (coef h p (res h p f) #A * coef h p (res h p f) #B) * (ξ (I.1, A) * ξ (J.1, B)) ∂(gauss (Bool × Finset (Fin n))) =
      if I.1 = J.1 ∧ A ⊆ J.2 ∧ 2 ≤ #A then coef h p (res h p f) #A ^ 2 else 0 := by
    intro A
    rw [integral_finsetSum _ fun B _ => (pair_int _ _).const_mul _]
    simp only [integral_const_mul, pair_mean, Prod.mk.injEq]
    by_cases hs : I.1 = J.1
    · simp only [hs, true_and, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq]
      simp only [mem_filter, mem_powerset, sq]
    · simp [hs]
  simp only [e2]
  by_cases hs : I.1 = J.1
  · simp only [hs, true_and, if_true]
    rw [← sum_filter]
    have e3 : ({A ∈ I.2.powerset.filter (fun A => 2 ≤ #A) | A ⊆ J.2 ∧ 2 ≤ #A} : Finset (Finset (Fin n))) =
        (I.2 ∩ J.2).powerset.filter fun A => 2 ≤ #A := by
      ext A; simp only [mem_filter, mem_powerset, subset_inter_iff]; tauto
    rw [e3, sum_filter]
    rw [Finset.sum_powerset_apply_card (fun j => if 2 ≤ j then coef h p (res h p f) j ^ 2 else 0)]
    have e4 : Icc 2 #(I.2 ∩ J.2) = (range (#(I.2 ∩ J.2) + 1)).filter fun j => 2 ≤ j := by
      ext j; simp only [mem_Icc, mem_filter, mem_range]; omega
    rw [e4, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul]; split_ifs <;> simp
  · simp [hs]

/-- The squares of the coefficients add up to one. -/
theorem unit_variance (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) :
    ∑ j ∈ Icc 2 h, (h.choose j : ℝ) * coef h p (res h p f) j ^ 2 = 1 := by
  have h2 := nonaffine_two hf
  have hP := parseval (S := Fin h) p0 p1 (fun x => lam p x * res h p f #x)
  have c : ∀ A : Finset (Fin h), coord p (fun x => lam p x * res h p f #x) A = coef h p (res h p f) #A := by
    intro A
    have := coef_eq p (res h p f) A
    rw [Fintype.card_fin] at this
    rw [← this]; rfl
  simp only [c] at hP
  have l : ∑ x : Finset (Fin h), (lam p x * res h p f #x) ^ 2 / lam p x = 1 := by
    rw [← res_square p0 p1 hf]
    have := mean_words (S := Fin h) p (fun t => res h p f t ^ 2)
    rw [Fintype.card_fin] at this
    rw [← this]
    refine sum_congr rfl fun x _ => ?_
    have := (lam_pos p0 p1 x).ne'
    field_simp
  rw [l, ← powerset_univ, Finset.sum_powerset_apply_card (fun j => coef h p (res h p f) j ^ 2), card_univ, Fintype.card_fin] at hP
  have c0 : coef h p (res h p f) 0 = 0 := by rw [coef_zero]; exact res_mean p0 p1 f
  have c1 : coef h p (res h p f) 1 = 0 := coef_one p0 p1 _ (res_bit p0 p1 (by omega) f) (res_mean p0 p1 f) (by omega)
  have e4 : Icc 2 h = (range (h + 1)).filter fun j => 2 ≤ j := by
    ext j; simp only [mem_Icc, mem_filter, mem_range]; omega
  rw [e4, sum_filter, hP]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  split_ifs with hj
  · rfl
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · rw [c0]; ring
    · rw [c1]; ring

/-- tau^2 is the least mean square distance from an affine function. -/
theorem tau_least (p0 : 0 < p) (p1 : p < 1) (h0 : 0 < h) (f : ℕ → ℝ) :
    IsLeast {v : ℝ | ∃ a b : ℝ, v = bern h p fun t => (f t - a - b * t) ^ 2} (tau h p f ^ 2) := by
  set r : ℕ → ℝ := fun t => f t - bern h p f - slope h p f * (t - h * p) with hr
  have s : tau h p f ^ 2 = bern h p fun t => r t ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun t ht => mul_nonneg (weight_pos p0 p1 (Nat.lt_succ_iff.1 (mem_range.1 ht))).le (sq_nonneg _))
  have r0 : bern h p r = 0 := by
    have e : r = fun t => f t + ((-bern h p f) * 1 + (-slope h p f) * ((t : ℝ) - h * p)) := by funext t; simp only [hr]; ring
    rw [e, bern_add f (fun t => (-bern h p f) * 1 + (-slope h p f) * ((t : ℝ) - h * p)),
      bern_add (fun _ => (-bern h p f) * 1), bern_mul, bern_mul, bern_one, bern_first p0 p1]
    ring
  have r1 : bern h p (fun t => r t * ((t : ℝ) - h * p)) = 0 := by
    have e : (fun t : ℕ => r t * ((t : ℝ) - h * p)) = fun t =>
        (f t - bern h p f) * ((t : ℝ) - h * p) + (-slope h p f) * ((t : ℝ) - h * p) ^ 2 := by
      funext t; simp only [hr]; ring
    have q0 : 0 < 1 - p := by linarith
    have h1 : (0 : ℝ) < h := by exact_mod_cast h0
    rw [e, bern_add, bern_mul, bern_second p0 p1]
    unfold slope; field_simp; ring
  constructor
  · refine ⟨bern h p f - slope h p f * (h * p), slope h p f, ?_⟩
    rw [s]; congr 1; funext t; simp only [hr]; ring
  · rintro v ⟨a, b, rfl⟩
    set A := bern h p f - a - b * (h * p) with hA
    set B := slope h p f - b with hB
    have e : (fun t : ℕ => (f t - a - b * t) ^ 2) = fun t => r t ^ 2 +
        (2 * A * r t + (2 * B * (r t * ((t : ℝ) - h * p)) + (A + B * ((t : ℝ) - h * p)) ^ 2)) := by
      funext t; simp only [hr, hA, hB]; ring
    rw [e, bern_add, bern_add (fun t => 2 * A * r t), bern_add (fun t => 2 * B * (r t * ((t : ℝ) - h * p))), bern_mul, bern_mul,
      r0, r1, s]
    have : 0 ≤ bern h p fun t => (A + B * ((t : ℝ) - h * p)) ^ 2 :=
      sum_nonneg fun t ht => mul_nonneg (weight_pos p0 p1 (Nat.lt_succ_iff.1 (mem_range.1 ht))).le (sq_nonneg _)
    linarith

/-- On a regular table the linear term cancels. -/
theorem linear {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d < n) (hf : Nonaffine h f) {X : Table n} (hX : Regular X d)
    (I : Bool × Finset (Fin n)) (hI : #I.2 = h) :
    ∑ j, f (ones X I j) = n * bern h (d / n) f + tau h (d / n) f * score h (d / n) f X I := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have p0 : (0 : ℝ) < d / n := div_pos (by exact_mod_cast hd) n0
  have p1 : (d : ℝ) / n < 1 := by rw [div_lt_one n0]; exact_mod_cast hdn
  have t0 := (tau_pos p0 p1 hf).ne'
  have tot : ∑ j, (ones X I j : ℝ) = h * d := by
    have : ∑ j, ones X I j = h * d := by
      unfold ones
      simp only [card_filter]
      rw [sum_comm, ← hI, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter]
      unfold entry
      by_cases hs : I.1 = true
      · simp only [hs, ite_true]; exact hX.1 i
      · simp only [hs]; exact hX.2 i
    exact_mod_cast this
  unfold score res
  rw [← sum_div, mul_div_cancel₀ _ t0, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, tot]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

end BallsNormal
