module

public import Review.MatchingProof.Capacity
public import Review.DiagonalBoundaryProof.Bits
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-! # Selecting a group total keeps stability

The part of a product of positive forms in which s rows use the first group of columns, for fixed positive values of
the second group. It has no zeros in a half plane because all roots of a product of a z + b do not change side
under differentiation. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalBoundary
open Finset MvPolynomial Matching

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The product of the linear forms of the rows in S. -/
def rows (a : ι → σ → ℝ) (S : Finset ι) : MvPolynomial σ ℂ := ∏ i ∈ S, ∑ j, C (a i j : ℂ) * X j

lemma rows_good [Nonempty σ] {a : ι → σ → ℝ} (a0 : ∀ i j, 0 < a i j) (S : Finset ι) : Good #S (rows a S) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : rows a ∅ = 1 := by simp [rows]
    rw [e, card_empty]
    refine ⟨fun m hm => ?_, fun m hm => ⟨1, one_pos, ?_⟩, fun w z _ => by simp⟩
    · rw [coeff_one, ite_eq_right]
      rintro rfl; simp at hm
    · rw [(Finsupp.degree_eq_zero_iff m).1 hm]; simp
  | insert i S hi ih =>
    have e : rows a (insert i S) = (∑ j, C (a i j : ℂ) * X j) * rows a S := by unfold rows; rw [prod_insert hi]
    have co : ∀ m, (rows a (insert i S)).coeff m =
        ∑ j, (a i j : ℂ) * if j ∈ m.support then (rows a S).coeff (m - Finsupp.single j 1) else 0 := by
      intro m
      rw [e, sum_mul, coeff_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_assoc, coeff_C_mul, coeff_X_mul']
    have dg : ∀ (m : σ →₀ ℕ) (j : σ), j ∈ m.support → (m - Finsupp.single j 1).degree + 1 = m.degree := by
      intro m j hj
      have : m - Finsupp.single j 1 + Finsupp.single j 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)))
      conv_rhs => rw [← this, map_add, Finsupp.degree_single]
    rw [card_insert_of_notMem hi]
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun w z hz => ?_⟩
    · rw [co]
      apply sum_eq_zero
      intro j _
      split_ifs with c
      · rw [ih.hom, mul_zero]
        have := dg m j c; omega
      · rw [mul_zero]
    · have ex : ∀ j, ∃ r : ℝ, 0 ≤ r ∧ (j ∈ m.support → 0 < r) ∧
          ((a i j : ℂ) * if j ∈ m.support then (rows a S).coeff (m - Finsupp.single j 1) else 0) = r := by
        intro j
        split_ifs with c
        · obtain ⟨r, r0, hr⟩ := ih.pos (m - Finsupp.single j 1) (by have := dg m j c; omega)
          exact ⟨a i j * r, (mul_pos (a0 i j) r0).le, fun _ => mul_pos (a0 i j) r0, by rw [hr]; push_cast; rfl⟩
        · exact ⟨0, le_rfl, fun d => absurd d c, by simp⟩
      choose r r0 r1 hr using ex
      refine ⟨∑ j, r j, ?_, by rw [co, sum_congr rfl fun j _ => hr j]; push_cast; rfl⟩
      have ne : m.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]; rintro rfl; simp at hm
      obtain ⟨j, hj⟩ := ne
      exact sum_pos' (fun j _ => r0 j) ⟨j, mem_univ _, r1 j hj⟩
    · rw [e, map_mul]
      refine mul_ne_zero (fun c => ?_) (ih.stable w z hz)
      have : 0 < (w * eval z (∑ j, C (a i j : ℂ) * X j)).re := by
        rw [map_sum, mul_sum, Complex.re_sum]
        apply sum_pos _ univ_nonempty
        intro j _
        rw [map_mul, eval_C, eval_X, show w * ((a i j : ℂ) * z j) = (a i j : ℂ) * (w * z j) by ring, Complex.re_ofReal_mul]
        exact mul_pos (a0 i j) (hz j)
      rw [c] at this; simp at this


/-! ## One variable -/

lemma derivative_ne {w : ℂ} {P : Polynomial ℂ} (h : ∀ t, 0 ≤ (w * t).re → P.eval t ≠ 0) (d : P.natDegree ≠ 0) :
    ∀ t, 0 ≤ (w * t).re → P.derivative.eval t ≠ 0 := by
  intro z hz
  have e0 := h z hz
  have P0 : P ≠ 0 := by rintro rfl; simp at d
  rw [(IsAlgClosed.splits P).eval_derivative_eq_eval_mul_sum e0]
  refine mul_ne_zero e0 fun c => ?_
  have card : P.roots ≠ 0 := by
    intro c
    have := (IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [c] at this; exact d (by simpa using this)
  have pos := multiset_pos (fun r => (1 / (w * (z - r))).re) P.roots (by
    intro r hr
    have r1 : (w * r).re < 0 := by
      by_contra c
      exact h r (not_lt.1 c) (Polynomial.isRoot_of_mem_roots hr)
    have r2 : 0 < (w * (z - r)).re := by rw [mul_sub, Complex.sub_re]; linarith
    rw [one_div, Complex.inv_re]
    refine div_pos r2 (Complex.normSq_pos.2 ?_)
    intro c; rw [c] at r2; simp at r2) card
  have e2 : (P.roots.map fun r => (1 / (w * (z - r))).re).sum = (w⁻¹ * (P.roots.map fun r => 1 / (z - r)).sum).re := by
    rw [← Multiset.sum_map_mul_left, ← Complex.reLm_coe, map_multiset_sum, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp only [Function.comp, Complex.reLm_coe]
    congr 1
    rw [one_div, one_div, mul_inv]
  rw [e2, c] at pos
  simp at pos

lemma coeff_ne {w : ℂ} : ∀ (s : ℕ) (P : Polynomial ℂ), (∀ t, 0 ≤ (w * t).re → P.eval t ≠ 0) → s ≤ P.natDegree → P.coeff s ≠ 0 := by
  intro s
  induction s with
  | zero => intro P h _; rw [Polynomial.coeff_zero_eq_eval_zero]; exact h 0 (by simp)
  | succ s ih =>
    intro P h d
    have := ih P.derivative (derivative_ne h (by omega)) (by rw [Polynomial.natDegree_derivative]; omega)
    rw [Polynomial.coeff_derivative] at this
    exact left_ne_zero_of_mul this

/-- Elementary symmetric functions of numbers in an open half plane do not vanish. -/
lemma select_ne {w : ℂ} {c : ι → ℂ} (hc : ∀ i, 0 < (w * c i).re) {b : ι → ℝ} (hb : ∀ i, 0 < b i) {s : ℕ} (hs : s ≤ Fintype.card ι) :
    ∑ t ∈ (univ : Finset ι).powersetCard s, (∏ i ∈ t, c i) * ∏ i ∈ univ \ t, (b i : ℂ) ≠ 0 := by
  set P : Polynomial ℂ := ∏ i : ι, (Polynomial.C (c i) * Polynomial.X + Polynomial.C (b i : ℂ)) with hP
  have c0 : ∀ i, c i ≠ 0 := by intro i e; have := hc i; rw [e] at this; simp at this
  have deg : P.natDegree = Fintype.card ι := by
    rw [hP, Polynomial.natDegree_prod]
    · rw [sum_congr rfl fun i _ => Polynomial.natDegree_linear (c0 i)]; simp
    · intro i _ e
      have := Polynomial.natDegree_linear (b := (b i : ℂ)) (c0 i)
      rw [e] at this; simp at this
  have nz : ∀ t, 0 ≤ ((starRingEnd ℂ) w * t).re → P.eval t ≠ 0 := by
    intro t ht
    rw [hP, Polynomial.eval_prod]
    refine prod_ne_zero_iff.2 fun i _ e => ?_
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C] at e
    have e1 : t * (c i * (starRingEnd ℂ) (c i)) = -((b i : ℂ) * (starRingEnd ℂ) (c i)) := by linear_combination (starRingEnd ℂ) (c i) * e
    rw [Complex.mul_conj] at e1
    have e2 := congrArg (fun x => ((starRingEnd ℂ) w * x).re) e1
    have e3 : ((starRingEnd ℂ) w * (starRingEnd ℂ) (c i)).re = (w * c i).re := by rw [← map_mul, Complex.conj_re]
    rw [← mul_assoc, Complex.re_mul_ofReal, show (starRingEnd ℂ) w * -((b i : ℂ) * (starRingEnd ℂ) (c i)) =
      -((b i : ℂ) * ((starRingEnd ℂ) w * (starRingEnd ℂ) (c i))) by ring, Complex.neg_re, Complex.re_ofReal_mul, e3] at e2
    have := mul_pos (hb i) (hc i)
    have := mul_nonneg ht (Complex.normSq_nonneg (c i))
    linarith
  have h := coeff_ne s P nz (by rw [deg]; exact hs)
  have e : P.coeff s = ∑ t ∈ (univ : Finset ι).powersetCard s, (∏ i ∈ t, c i) * ∏ i ∈ univ \ t, (b i : ℂ) := by
    rw [hP, prod_add, Polynomial.finsetSum_coeff]
    have : ∀ t ∈ (univ : Finset ι).powerset, (((∏ i ∈ t, Polynomial.C (c i) * Polynomial.X) *
        ∏ i ∈ univ \ t, Polynomial.C (b i : ℂ)) : Polynomial ℂ).coeff s =
        if #t = s then (∏ i ∈ t, c i) * ∏ i ∈ univ \ t, (b i : ℂ) else 0 := by
      intro t _
      rw [prod_mul_distrib, prod_const, ← map_prod, ← map_prod, mul_right_comm, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      simp only [eq_comm]
    rw [sum_congr rfl this, ← sum_filter, ← powersetCard_eq_filter]
  rwa [e] at h

/-! ## The selected part -/

/-- The part with s rows in the first group. The other rows have the values b. -/
def part (a : ι → σ → ℝ) (b : ι → ℝ) (s : ℕ) : MvPolynomial σ ℂ :=
  ∑ t ∈ (univ : Finset ι).powersetCard s, C (((∏ i ∈ univ \ t, b i : ℝ)) : ℂ) * rows a t

lemma part_good [Nonempty σ] {a : ι → σ → ℝ} (a0 : ∀ i j, 0 < a i j) {b : ι → ℝ} (hb : ∀ i, 0 < b i) {s : ℕ}
    (hs : s ≤ Fintype.card ι) : Good s (part a b s) where
  hom m hm := by
    unfold part; rw [coeff_sum]
    apply sum_eq_zero; intro t ht
    have := (mem_powersetCard.1 ht).2
    rw [coeff_C_mul, (rows_good a0 t).hom m (by rw [this]; exact hm), mul_zero]
  pos m hm := by
    have ex : ∀ t : Finset ι, ∃ r : ℝ, t ∈ (univ : Finset ι).powersetCard s → 0 < r ∧
        (C (((∏ i ∈ univ \ t, b i : ℝ)) : ℂ) * rows a t).coeff m = (r : ℂ) := by
      intro t
      by_cases ht : t ∈ (univ : Finset ι).powersetCard s
      · obtain ⟨r, r0, hr⟩ := (rows_good a0 t).pos m (by rw [(mem_powersetCard.1 ht).2]; exact hm)
        exact ⟨r * ∏ i ∈ univ \ t, b i, fun _ => ⟨mul_pos r0 (prod_pos fun i _ => hb i), by rw [coeff_C_mul, hr]; push_cast; ring⟩⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose r hr using ex
    refine ⟨∑ t ∈ (univ : Finset ι).powersetCard s, r t, sum_pos (fun t ht => (hr t ht).1) (powersetCard_nonempty.2 hs), ?_⟩
    unfold part; rw [coeff_sum, sum_congr rfl fun t ht => (hr t ht).2]; push_cast; rfl
  stable w z hz := by
    have c : ∀ i, 0 < (w * ∑ j, (a i j : ℂ) * z j).re := by
      intro i
      rw [mul_sum, Complex.re_sum]
      apply sum_pos _ univ_nonempty
      intro j _
      rw [show w * ((a i j : ℂ) * z j) = (a i j : ℂ) * (w * z j) by ring, Complex.re_ofReal_mul]
      exact mul_pos (a0 i j) (hz j)
    have := select_ne c hb hs
    unfold part rows
    simpa [map_sum, map_prod, mul_comm] using this

lemma part_val (a : ι → σ → ℝ) (b : ι → ℝ) (s : ℕ) (x : σ → ℝ) :
    Matching.val (part a b s) x = co (fun i => ∑ j, a i j * x j) b univ s := by
  unfold Matching.val part co wt rows
  rw [← Complex.ofReal_re (∑ t ∈ _, _)]
  congr 1
  push_cast
  simp [map_sum, map_prod, mul_comm]

end DiagonalBoundary
