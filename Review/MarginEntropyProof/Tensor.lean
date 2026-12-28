module

public import Review.MarginEntropyProof.Letter
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Whole words

Paper 8, Section 11.1, "Whole words": Minkowski's inequality tensorizes the
one-coordinate estimate. -/

noncomputable section
namespace MarginEntropy
open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- Minkowski for a finite family of nonnegative functions. -/
lemma minkowski {I : Type*} [Fintype I] {r : ℝ} (hr : 1 ≤ r) (s : Finset α) (g : α → I → ℝ)
    (g0 : ∀ a i, 0 ≤ g a i) :
    (∑ i, (∑ a ∈ s, g a i) ^ r) ^ (1 / r) ≤ ∑ a ∈ s, (∑ i, g a i ^ r) ^ (1 / r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show r ≠ 0 by linarith), Real.zero_rpow (show r⁻¹ ≠ 0 by positivity)]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (Real.Lp_add_le_of_nonneg univ hr (fun i _ => g0 a i)
      (fun i _ => sum_nonneg fun b _ => g0 b i)).trans (by gcongr)

/-- The form used in the induction. -/
lemma minkowski_pow {I : Type*} [Fintype I] {r C : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (g : α → I → ℝ)
    (g0 : ∀ a i, 0 ≤ g a i) (A : α → ℝ) (A0 : ∀ a, 0 ≤ A a) (h : ∀ a, ∑ i, g a i ^ r ≤ C * A a ^ r) :
    ∑ i, (∑ a, g a i) ^ r ≤ C * (∑ a, A a) ^ r := by
  have r0 : 0 < r := by linarith
  have H := minkowski hr univ g g0
  have H2 : ∑ a, (∑ i, g a i ^ r) ^ (1 / r) ≤ C ^ (1 / r) * ∑ a, A a := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    refine (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (g0 a i) _) (h a)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hC (Real.rpow_nonneg (A0 a) _), one_div, Real.rpow_rpow_inv (A0 a) r0.ne']
  have H3 := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun i _ =>
    Real.rpow_nonneg (sum_nonneg fun a _ => g0 a i) _) _) (H.trans H2) r0.le
  rw [one_div, Real.rpow_inv_rpow (sum_nonneg fun i _ =>
    Real.rpow_nonneg (sum_nonneg fun a _ => g0 a i) _) r0.ne',
    Real.mul_rpow (by positivity) (sum_nonneg fun a _ => A0 a), Real.rpow_inv_rpow hC r0.ne'] at H3
  exact H3

lemma sum_cons {β M : Type*} [Fintype β] [AddCommMonoid M] {t : ℕ} (f : (Fin (t + 1) → β) → M) :
    ∑ x, f x = ∑ a, ∑ x : Fin t → β, f (Fin.cons a x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t + 1) ↦ β)) f, Fintype.sum_prod_type]
  rfl

variable {q : ℕ} [NeZero q] {ψ : AddChar (ZMod q) ℂ}

/-- The weighted transform of a function on words. -/
def transform (ψ : AddChar (ZMod q) ℂ) (code : α → ZMod q) (ω : α → ℝ) {t : ℕ}
    (F : (Fin t → α) → ℂ) (ξ : Fin t → ZMod q) : ℂ :=
  ∑ x, ((∏ i, ω (x i) : ℝ) : ℂ) * F x * ψ (∑ i, ξ i * code (x i))

omit [NeZero q] in
lemma transform_cons (code : α → ZMod q) (ω : α → ℝ) {t : ℕ} (F : (Fin (t + 1) → α) → ℂ)
    (ζ : ZMod q) (ξ : Fin t → ZMod q) :
    transform ψ code ω F (Fin.cons ζ ξ) =
      ∑ a, (ω a : ℂ) * transform ψ code ω (fun x => F (Fin.cons a x)) ξ * ψ (ζ * code a) := by
  unfold transform
  rw [sum_cons]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    AddChar.map_add_eq_mul]
  push_cast; ring

theorem tensor {code : α → ZMod q} {ω : α → ℝ} {h : ℝ} (h0 : 0 < h) {L : ℕ} (hr : 1 ≤ h * (2 * L))
    (H : ∀ f : α → ℂ, ∑ ξ : ZMod q, ‖∑ x, (ω x : ℂ) * f x * ψ (ξ * code x)‖ ^ (2 * L) ≤
      q * (∑ x, ‖f x‖ ^ h⁻¹) ^ (h * (2 * L))) {t : ℕ} (F : (Fin t → α) → ℂ) :
    ∑ ξ, ‖transform ψ code ω F ξ‖ ^ (2 * L) ≤
      (q : ℝ) ^ t * (∑ x, ‖F x‖ ^ h⁻¹) ^ (h * (2 * L)) := by
  have pw : ∀ x : ℝ, 0 ≤ x → (x ^ h⁻¹) ^ (h * (2 * L)) = x ^ (2 * L) := by
    intro x hx
    rw [Real.rpow_mul (by positivity), Real.rpow_inv_rpow hx h0.ne']
    exact_mod_cast Real.rpow_natCast x (2 * L)
  induction t with
  | zero =>
    simp only [transform, Fintype.sum_unique, univ_eq_empty, prod_empty, sum_empty,
      AddChar.map_zero_eq_one, mul_one, pow_zero, one_mul, Complex.ofReal_one]
    rw [pw _ (norm_nonneg _)]
  | succ t ih =>
    rw [sum_cons, sum_comm]
    simp_rw [transform_cons]
    refine (sum_le_sum fun ξ _ => H fun a => transform ψ code ω (fun x => F (Fin.cons a x)) ξ).trans ?_
    rw [← mul_sum, pow_succ', mul_assoc, sum_cons (fun x => ‖F x‖ ^ h⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    refine minkowski_pow hr (by positivity) _ (fun a i => by positivity) _
      (fun a => sum_nonneg fun x _ => by positivity) fun a => ?_
    refine le_trans (le_of_eq (sum_congr rfl fun ξ _ => pw _ (norm_nonneg _))) (ih _)

/-- The Fourier moment of the uniform law on a set of words of bounded weight. -/
theorem word_moment [DecidableEq α] {code : α → ZMod q} {w : α → ℝ} {a B : ℝ} {L : ℕ} (w0 : ∀ x, 0 < w x)
    (a0 : 0 < a) (aL : a < L) (hL : 1 ≤ L)
    (H : ∀ f : α → ℂ, ∑ ξ : ZMod q,
      ‖∑ x, ((w x ^ (a / (2 * L)) : ℝ) : ℂ) * f x * ψ (ξ * code x)‖ ^ (2 * L) ≤
        q * (∑ x, ‖f x‖ ^ (1 - a / (2 * L))⁻¹) ^ ((1 - a / (2 * L)) * (2 * L)))
    {t : ℕ} (D : Finset (Fin t → α)) (hD : D.Nonempty)
    (hB : ∀ x ∈ D, Real.exp (-B) ≤ ∏ i, w (x i)) :
    ∑ ξ : Fin t → ZMod q, ‖𝔼 x ∈ D, ψ (∑ i, ξ i * code (x i))‖ ^ (2 * L) ≤
      (q : ℝ) ^ t * ((D.card : ℝ) ^ (-a) * Real.exp (a * B)) := by
  have Lr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set e : ℝ := a / (2 * L) with he
  have e0 : 0 < e := by positivity
  have e1 : e < 1 / 2 := by rw [he, div_lt_iff₀ (by positivity)]; linarith
  have eL : e * (2 * L) = a := by rw [he]; field_simp
  have h0 : 0 < 1 - e := by linarith
  have D0 : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  set F : (Fin t → α) → ℂ := fun x => if x ∈ D then (((∏ i, w (x i) ^ e)⁻¹ : ℝ) : ℂ) else 0 with hF
  have T := tensor (ω := fun x => w x ^ e) h0 (by nlinarith) H F
  have hT : ∀ ξ, transform ψ code (fun x => w x ^ e) F ξ = ∑ x ∈ D, ψ (∑ i, ξ i * code (x i)) := by
    intro ξ
    unfold transform
    rw [← sum_filter_add_sum_filter_not univ (· ∈ D)]
    rw [sum_eq_zero (s := filter (fun x => x ∉ D) univ) (fun x hx => by simp [hF, (mem_filter.1 hx).2]), add_zero,
      filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    have : (∏ i, w (x i) ^ e) ≠ 0 := (prod_pos fun i _ => Real.rpow_pos_of_pos (w0 _) _).ne'
    rw [hF]; simp only [hx, ite_true]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ this, Complex.ofReal_one, one_mul]
  have hS : ∑ x, ‖F x‖ ^ (1 - e)⁻¹ ≤ D.card * Real.exp (B * e * (1 - e)⁻¹) := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ D),
      sum_eq_zero (s := filter (fun x => x ∉ D) univ) (fun x hx => by
        simp [hF, (mem_filter.1 hx).2, Real.zero_rpow (inv_ne_zero h0.ne')]), add_zero,
      filter_mem_eq_inter, univ_inter, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    have pp : 0 < ∏ i, w (x i) := prod_pos fun i _ => w0 _
    rw [Real.exp_mul]
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
    rw [hF]; simp only [hx, ite_true]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (prod_nonneg fun i _ => Real.rpow_nonneg (w0 _).le _)),
      Real.finsetProd_rpow _ _ (fun i _ => (w0 _).le), Real.exp_mul, ← Real.inv_rpow pp.le]
    apply Real.rpow_le_rpow (by positivity) _ e0.le
    rw [inv_le_comm₀ pp (Real.exp_pos _), ← Real.exp_neg]
    exact hB x hx
  simp_rw [hT] at T
  have exp1 : (1 - e) * (2 * L) = 2 * L - a := by rw [sub_mul, one_mul, eL]
  have bound : (∑ x, ‖F x‖ ^ (1 - e)⁻¹) ^ ((1 - e) * (2 * L)) ≤
      (D.card : ℝ) ^ (2 * L - a : ℝ) * Real.exp (a * B) := by
    refine (Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hS (by positivity)).trans_eq ?_
    rw [Real.mul_rpow D0.le (Real.exp_pos _).le, exp1, ← exp1, ← Real.exp_mul, exp1]
    congr 2
    rw [← exp1, mul_assoc, ← mul_assoc _ (1 - e), inv_mul_cancel₀ h0.ne', one_mul, mul_assoc, eL, mul_comm]
  simp_rw [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  refine T.trans ?_
  rw [mul_assoc]
  gcongr
  refine bound.trans_eq ?_
  rw [mul_right_comm, ← Real.rpow_natCast (D.card : ℝ) (2 * L), ← Real.rpow_add D0]
  push_cast; ring_nf

end MarginEntropy
