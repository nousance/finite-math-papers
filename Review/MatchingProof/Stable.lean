module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

/-! # Gurvits' capacity bound

Homogeneous polynomials with positive coefficients and no zeros in any open half plane. The variables are never
set to zero, so no limit theorem for zeros is needed. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace Matching
open Finset MvPolynomial
open scoped Nat

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure Good (D : ℕ) (q : MvPolynomial σ ℂ) : Prop where
  hom : ∀ m : σ →₀ ℕ, m.degree ≠ D → q.coeff m = 0
  pos : ∀ m : σ →₀ ℕ, m.degree = D → ∃ r : ℝ, 0 < r ∧ q.coeff m = r
  stable : ∀ (w : ℂ) (z : σ → ℂ), (∀ j, 0 < (w * z j).re) → eval z q ≠ 0

/-! ## Restriction to a line -/

/-- q as a polynomial in the variable j. -/
def line (q : MvPolynomial σ ℂ) (z : σ → ℂ) (j : σ) : Polynomial ℂ :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (z i)) q

lemma eval_line (q : MvPolynomial σ ℂ) (z : σ → ℂ) (j : σ) (t : ℂ) :
    (line q z j).eval t = eval (Function.update z j t) q := by
  unfold line
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

lemma derivative_line (q : MvPolynomial σ ℂ) (z : σ → ℂ) (j : σ) :
    (line q z j).derivative = line (pderiv j q) z j := by
  unfold line
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, aeval_X, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, aeval_X, pderiv_X]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h, Pi.single_apply, Ne.symm h]; ring

lemma line_eq (q : MvPolynomial σ ℂ) (z : σ → ℂ) (j : σ) : line q z j =
    ∑ m ∈ q.support, Polynomial.C (q.coeff m * ∏ i ∈ univ.erase j, z i ^ m i) * Polynomial.X ^ m j := by
  unfold line
  rw [aeval_def, eval₂_eq']
  apply sum_congr rfl
  intro m _
  rw [← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl, Polynomial.C_mul, map_prod,
    prod_congr rfl (g := fun i => Polynomial.C (z i ^ m i))
      (fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi), Polynomial.C_pow])]
  change Polynomial.C _ * _ = _
  ring

variable {D : ℕ} {q : MvPolynomial σ ℂ}

lemma apply_le_degree (m : σ →₀ ℕ) (j : σ) : m j ≤ m.degree := by
  rw [Finsupp.degree_eq_sum]; exact single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma eq_single {m : σ →₀ ℕ} {j : σ} (h : m j = m.degree) : m = Finsupp.single j m.degree := by
  ext i
  rcases eq_or_ne i j with rfl | c
  · rw [h, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne c]
    have a : m.degree = m j + ∑ k ∈ univ.erase j, m k := by rw [Finsupp.degree_eq_sum, add_sum_erase _ _ (mem_univ j)]
    have b := single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨c, mem_univ i⟩)
    omega

lemma Good.degree_of (h : Good D q) : ∀ m ∈ q.support, m.degree = D := by
  intro m hm; by_contra c; exact (mem_support_iff.1 hm) (h.hom m c)

lemma Good.coeff_line (h : Good D q) (z : σ → ℂ) (j : σ) : (line q z j).coeff D = q.coeff (Finsupp.single j D) := by
  rw [line_eq, Polynomial.finsetSum_coeff, sum_eq_single (Finsupp.single j D)]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by simp), prod_eq_one, mul_one]
    intro i hi
    rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hi), pow_zero]
  · intro m hm hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
    intro e
    apply hne
    have := eq_single (m := m) (j := j) (by rw [← e, h.degree_of m hm])
    rw [h.degree_of m hm] at this
    exact this
  · intro c; rw [notMem_support_iff.1 c]; simp

lemma Good.degree_line (h : Good D q) (z : σ → ℂ) (j : σ) : (line q z j).natDegree = D := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [line_eq]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [← h.degree_of m hm]; exact apply_le_degree m j
  · obtain ⟨r, r0, hr⟩ := h.pos (Finsupp.single j D) (by simp)
    rw [h.coeff_line, hr]; exact_mod_cast r0.ne'

lemma multiset_pos {ι : Type} (f : ι → ℝ) (s : Multiset ι) (h : ∀ a ∈ s, 0 < f a) (h0 : s ≠ 0) : 0 < (s.map f).sum := by
  have nn : ∀ s : Multiset ι, (∀ a ∈ s, 0 < f a) → 0 ≤ (s.map f).sum := by
    intro s h
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact (h a ha).le
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl h0
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have := h a (Multiset.mem_cons_self a s)
    have := nn s fun b hb => h b (Multiset.mem_cons_of_mem hb)
    linarith

/-- The derivative in one variable has no zeros either. -/
lemma Good.pderiv (h : Good (D + 1) q) (j : σ) : Good D (MvPolynomial.pderiv j q) where
  hom m hm := by
    rw [coeff_pderiv, h.hom, zero_mul]
    rw [map_add, Finsupp.degree_single]; omega
  pos m hm := by
    obtain ⟨r, r0, hr⟩ := h.pos (m + Finsupp.single j 1) (by rw [map_add, Finsupp.degree_single, hm])
    refine ⟨r * (m j + 1), by positivity, ?_⟩
    rw [coeff_pderiv, hr]; push_cast; rfl
  stable w z hz := by
    have deg := h.degree_line z j
    set P := line q z j with hP
    have e : ∀ t : ℂ, 0 < (w * t).re → P.eval t ≠ 0 := by
      intro t ht
      rw [hP, eval_line]
      apply h.stable w
      intro i
      by_cases c : i = j
      · subst c; simpa using ht
      · simpa [c] using hz i
    have P0 : P ≠ 0 := by intro c; rw [c] at deg; simp at deg
    have e0 := e (z j) (hz j)
    have goal : P.derivative.eval (z j) = eval z (MvPolynomial.pderiv j q) := by
      rw [hP, derivative_line, eval_line, Function.update_eq_self]
    rw [← goal, (IsAlgClosed.splits P).eval_derivative_eq_eval_mul_sum e0]
    refine mul_ne_zero e0 fun c => ?_
    have w0 : w ≠ 0 := by rintro rfl; simpa using hz j
    have card : P.roots ≠ 0 := by
      intro c
      have := (IsAlgClosed.splits P).natDegree_eq_card_roots
      rw [c, deg] at this; simp at this
    have pos := multiset_pos (fun r => (1 / (w * (z j - r))).re) P.roots (by
      intro r hr
      have r1 : (w * r).re ≤ 0 := by
        by_contra c
        exact e r (not_le.1 c) (Polynomial.isRoot_of_mem_roots hr)
      have r2 : 0 < (w * (z j - r)).re := by rw [mul_sub, Complex.sub_re]; linarith [hz j]
      rw [one_div, Complex.inv_re]
      refine div_pos r2 (Complex.normSq_pos.2 ?_)
      intro c; rw [c] at r2; simp at r2) card
    have e2 : (P.roots.map fun r => (1 / (w * (z j - r))).re).sum = (w⁻¹ * (P.roots.map fun r => 1 / (z j - r)).sum).re := by
      rw [← Multiset.sum_map_mul_left, ← Complex.reLm_coe, map_multiset_sum, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro r _
      simp only [Function.comp, Complex.reLm_coe]
      congr 1
      rw [one_div, one_div, mul_inv]
    rw [e2, c] at pos
    simp at pos

/-! ## Positive real points -/

/-- The value at a real point. -/
def val (q : MvPolynomial σ ℂ) (x : σ → ℝ) : ℝ := (eval (fun j => (x j : ℂ)) q).re

lemma real_root (h : Good D q) {x : σ → ℝ} (x0 : ∀ i, 0 < x i) (j : σ) {r : ℂ}
    (hr : (line q (fun i => (x i : ℂ)) j).eval r = 0) : ∃ ρ : ℝ, 0 ≤ ρ ∧ r = -ρ := by
  by_contra c
  rw [eval_line] at hr
  have r1 : 0 < r.re + ‖r‖ := by
    have a := Complex.abs_re_le_norm r
    have b := neg_abs_le r.re
    refine lt_of_le_of_ne (by linarith) fun e => c ⟨‖r‖, norm_nonneg _, ?_⟩
    have : r.im = 0 := by
      have := Complex.sq_norm r
      rw [Complex.normSq_apply] at this
      have h2 : ‖r‖ = -r.re := by linarith
      rw [h2] at this
      nlinarith
    apply Complex.ext
    · rw [Complex.neg_re, Complex.ofReal_re]; linarith
    · simp [this]
  have n0 : 0 < ‖r‖ := by
    rw [norm_pos_iff]; rintro rfl; simp at r1
  -- the rotation by half the argument of r
  refine h.stable (‖r‖ + (starRingEnd ℂ) r) _ ?_ hr
  intro i
  by_cases e : i = j
  · subst e
    rw [Function.update_self]
    have : ((‖r‖ + (starRingEnd ℂ) r) * r).re = ‖r‖ * (r.re + ‖r‖) := by
      have := Complex.sq_norm r
      rw [Complex.normSq_apply] at this
      simp [Complex.mul_re, Complex.add_re]
      nlinarith
    rw [this]; positivity
  · rw [Function.update_of_ne e]
    have : ((‖r‖ + (starRingEnd ℂ) r) * (x i : ℂ)).re = (r.re + ‖r‖) * x i := by
      rw [Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re, Complex.conj_re]; ring
    rw [this]; exact mul_pos r1 (x0 i)

lemma amgm {M : ℝ} (M0 : 0 < M) (s : Multiset ℝ) (h : ∀ a ∈ s, 0 ≤ a) :
    s.prod ≤ M ^ (Multiset.card s) * Real.exp (s.sum / M - Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have i := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have a0 := h a (Multiset.mem_cons_self a s)
    have e := Real.add_one_le_exp (a / M - 1)
    have a1 : a ≤ M * Real.exp (a / M - 1) := by
      calc a = M * (a / M - 1 + 1) := by field_simp; ring
        _ ≤ _ := by gcongr
    rw [Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons]
    calc a * s.prod ≤ (M * Real.exp (a / M - 1)) * (M ^ (Multiset.card s) * Real.exp (s.sum / M - Multiset.card s)) := by
          gcongr
          apply Multiset.prod_nonneg
          intro b hb; exact h b (Multiset.mem_cons_of_mem hb)
      _ = M ^ (Multiset.card s + 1) * (Real.exp (a / M - 1) * Real.exp (s.sum / M - Multiset.card s)) := by ring
      _ = _ := by
          rw [← Real.exp_add]; congr 2; push_cast; ring

/-- Growth along one variable. -/
lemma growth (h : Good (D + 1) q) {x : σ → ℝ} (x0 : ∀ i, 0 < x i) (j : σ) {t : ℝ} (t0 : 0 ≤ t) :
    0 < val q x ∧ 0 < val (MvPolynomial.pderiv j q) x ∧
    val q (Function.update x j (x j + t)) ≤ val q x * (1 + t * val (MvPolynomial.pderiv j q) x / ((D + 1) * val q x)) ^ (D + 1) := by
  set z : σ → ℂ := fun i => (x i : ℂ) with hz
  set P := line q z j with hP
  have k0 : (0 : ℝ) < D + 1 := by positivity
  have card : Multiset.card P.roots = D + 1 := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]; exact h.degree_line z j
  obtain ⟨l, l0, hl⟩ := h.pos (Finsupp.single j (D + 1)) (by simp)
  have lead : P.leadingCoeff = l := by
    rw [← hl, Polynomial.leadingCoeff, hP, h.degree_line z j, h.coeff_line]
  have root : ∀ r ∈ P.roots, ∃ ρ : ℝ, 0 ≤ ρ ∧ r = -ρ := fun r hr => real_root h x0 j (Polynomial.isRoot_of_mem_roots hr)
  -- the roots are real
  obtain ⟨S, S0, hS⟩ : ∃ S : Multiset ℝ, (∀ ρ ∈ S, 0 ≤ ρ) ∧ P.roots = S.map fun ρ : ℝ => -(ρ : ℂ) := by
    refine ⟨P.roots.map fun r => -r.re, fun ρ hρ => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hρ
      obtain ⟨ρ, h0, rfl⟩ := root r hr
      simpa using h0
    · rw [Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id P.roots]
      apply Multiset.map_congr rfl
      intro r hr
      obtain ⟨ρ, h0, rfl⟩ := root r hr
      simp
  have cS : Multiset.card S = D + 1 := by rw [← card, hS, Multiset.card_map]
  have value : ∀ u : ℝ, P.eval (u : ℂ) = ((l * (S.map fun ρ => u + ρ).prod : ℝ) : ℂ) := by
    intro u
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, lead, hS, Multiset.map_map, Complex.ofReal_mul]
    congr 1
    rw [← Complex.ofRealHom_eq_coe (Multiset.prod _), map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro ρ _
    simp
  have s0 := x0 j
  have pp : ∀ u : ℝ, 0 < u → 0 < (S.map fun ρ => u + ρ).prod := by
    intro u hu
    apply Multiset.prod_pos
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 ha
    have := S0 ρ hρ; linarith
  have v1 : val q x = l * (S.map fun ρ => x j + ρ).prod := by
    have := value (x j)
    rw [hP, eval_line, show Function.update z j (x j : ℂ) = z from Function.update_eq_self j z] at this
    unfold val; rw [this, Complex.ofReal_re]
  have v2 : val q (Function.update x j (x j + t)) = l * (S.map fun ρ => x j + t + ρ).prod := by
    have := value (x j + t)
    rw [hP, eval_line] at this
    unfold val
    rw [← Complex.ofReal_re (l * _), ← this]
    congr 3
    funext i
    by_cases c : i = j
    · subst c; simp
    · simp [c, hz]
  have g0 : 0 < val q x := by rw [v1]; exact mul_pos l0 (pp _ s0)
  have v3 : val (MvPolynomial.pderiv j q) x = val q x * (S.map fun ρ => 1 / (x j + ρ)).sum := by
    have e0 : P.eval (x j : ℂ) ≠ 0 := by
      rw [value]; exact_mod_cast (mul_pos l0 (pp _ s0)).ne'
    have := (IsAlgClosed.splits P).eval_derivative_eq_eval_mul_sum e0
    rw [value, ← v1, hS, Multiset.map_map, hP, derivative_line, eval_line,
      show Function.update z j (x j : ℂ) = z from Function.update_eq_self j z] at this
    unfold val at this ⊢
    rw [this, Complex.re_ofReal_mul]
    congr 1
    rw [← Complex.ofReal_re (Multiset.sum _), ← Complex.ofRealHom_eq_coe (Multiset.sum _), map_multiset_sum, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro ρ _
    simp
  have T0 : 0 < (S.map fun ρ => 1 / (x j + ρ)).sum := by
    apply multiset_pos
    · intro ρ hρ; have := S0 ρ hρ; positivity
    · rintro rfl; simp at cS
  refine ⟨g0, by rw [v3]; positivity, ?_⟩
  rw [v3, show t * (val q x * (S.map fun ρ => 1 / (x j + ρ)).sum) / ((D + 1) * val q x) =
    t * (S.map fun ρ => 1 / (x j + ρ)).sum / (D + 1) by field_simp, v2]
  set T := (S.map fun ρ => 1 / (x j + ρ)).sum with hT
  have M0 : 0 < 1 + t * T / (D + 1) := by positivity
  have fac : (S.map fun ρ => x j + t + ρ).prod = (S.map fun ρ => x j + ρ).prod * (S.map fun ρ => 1 + t * (1 / (x j + ρ))).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro ρ hρ
    have : 0 < x j + ρ := by have := S0 ρ hρ; positivity
    field_simp; ring
  have am := amgm M0 (S.map fun ρ => 1 + t * (1 / (x j + ρ))) (by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 ha
    have := S0 ρ hρ; positivity)
  have su : (S.map fun ρ => 1 + t * (1 / (x j + ρ))).sum = (D + 1) * (1 + t * T / (D + 1)) := by
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, ← hT, Multiset.map_const', Multiset.sum_replicate, cS]
    field_simp; push_cast; ring
  rw [su, Multiset.card_map, cS, mul_div_cancel_right₀ _ M0.ne'] at am
  push_cast at am
  rw [sub_self, Real.exp_zero, mul_one] at am
  rw [fac, v1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left am (mul_pos l0 (pp _ s0)).le

end Matching
