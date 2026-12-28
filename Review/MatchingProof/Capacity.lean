module

public import Review.MatchingProof.Stable
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The lower bound of Egorychev and Falikman, by Gurvits' proof -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace Matching
open Finset MvPolynomial
open scoped Nat

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- ((D-1)/D)^(D-1). -/
def gur (D : ℕ) : ℝ := (((D : ℝ) - 1) / D) ^ (D - 1)

lemma one_step (D : ℕ) {W s g0 g1 : ℝ} (hW : 0 ≤ W) (hs : 0 < s) (h0 : 0 < g0) (h1 : 0 < g1)
    (h : ∀ t : ℝ, 0 ≤ t → W * (s + t) ≤ g0 * (1 + t * g1 / ((D + 1) * g0)) ^ (D + 1)) : W * gur (D + 1) ≤ g1 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have : gur (0 + 1) = 1 := by simp [gur]
    rw [this, mul_one]
    by_contra c
    push Not at c
    have t0 : 0 < g0 / (W - g1) := div_pos h0 (by linarith)
    have := h _ t0.le
    have e : g0 * (1 + g0 / (W - g1) * g1 / (((0 : ℕ) + 1) * g0)) ^ (0 + 1) = g0 + g0 / (W - g1) * g1 := by
      push_cast; field_simp; ring
    rw [e] at this
    have e2 : g0 / (W - g1) * (W - g1) = g0 := div_mul_cancel₀ _ (by linarith)
    have : 0 < W * s := mul_pos (by linarith) hs
    nlinarith
  · have d0 : (0 : ℝ) < D := by exact_mod_cast hD
    have := h ((D + 1) * g0 / (D * g1)) (by positivity)
    have e : 1 + (D + 1) * g0 / (D * g1) * g1 / ((D + 1) * g0) = ((D : ℝ) + 1) / D := by field_simp
    rw [e] at this
    have w : W * ((D + 1) * g0 / (D * g1)) ≤ g0 * (((D : ℝ) + 1) / D) ^ (D + 1) := by
      refine le_trans ?_ this
      apply mul_le_mul_of_nonneg_left _ hW; linarith
    have e3 : gur (D + 1) = (((D : ℝ) + 1) / D)⁻¹ ^ D := by
      unfold gur; push_cast; rw [inv_div, show (D : ℝ) + 1 - 1 = D by ring]
    have p0 : (0 : ℝ) < (((D : ℝ) + 1) / D) ^ D := by positivity
    rw [e3, inv_pow, ← div_eq_mul_inv, div_le_iff₀ p0]
    have k : (0 : ℝ) < (D + 1) * g0 / (D * g1) := by positivity
    apply le_of_mul_le_mul_right _ k
    refine w.trans (le_of_eq ?_)
    rw [pow_succ]
    generalize (((D : ℝ) + 1) / D) ^ D = Q
    field_simp

/-- Gurvits' theorem for the monomial of the variables in T. -/
theorem capacity : ∀ (D : ℕ) (T : Finset σ), #T = D → ∀ q : MvPolynomial σ ℂ, Good D q → ∀ c : ℝ, 0 ≤ c →
    (∀ x : σ → ℝ, (∀ i, 0 < x i) → c * ∏ i ∈ T, x i ≤ val q x) →
    c * ∏ k ∈ range D, gur (k + 1) ≤ (q.coeff (∑ i ∈ T, Finsupp.single i 1)).re := by
  intro D
  induction D with
  | zero =>
    intro T hT q hq c c0 h
    rw [card_eq_zero] at hT
    subst hT
    have := h (fun _ => 1) (fun _ => one_pos)
    simp only [prod_empty, range_zero, sum_empty] at this ⊢
    refine this.trans (le_of_eq ?_)
    have e : q = C (q.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with c
      · rw [c]
      · exact hq.hom m fun d => c ((Finsupp.degree_eq_zero_iff m).1 d)
    unfold val
    conv_lhs => rw [e]
    simp
  | succ D ih =>
    intro T hT q hq c c0 h
    obtain ⟨j, hj⟩ : T.Nonempty := card_pos.1 (by omega)
    have hg : 0 ≤ gur (D + 1) := by
      unfold gur; push_cast; rw [show (D : ℝ) + 1 - 1 = D by ring]; positivity
    have step := ih (T.erase j) (by rw [card_erase_of_mem hj, hT]; rfl) _ (hq.pderiv j) (c * gur (D + 1))
      (mul_nonneg c0 hg) (by
        intro x x0
        have P0 : 0 < ∏ i ∈ T.erase j, x i := prod_pos fun i _ => x0 i
        obtain ⟨a, b, -⟩ := growth hq x0 j (t := 0) le_rfl
        have := one_step D (W := c * ∏ i ∈ T.erase j, x i) (mul_nonneg c0 P0.le) (x0 j) a b (by
          intro t t0
          refine le_trans ?_ (growth hq x0 j t0).2.2
          refine le_trans (le_of_eq ?_) (h (Function.update x j (x j + t)) ?_)
          · rw [← mul_prod_erase T _ hj, Function.update_self,
              prod_congr rfl (g := fun i => x i) fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ x]
            ring
          · intro i
            by_cases e : i = j
            · subst e; rw [Function.update_self]; linarith [x0 i]
            · rw [Function.update_of_ne e]; exact x0 i)
        linarith)
    have e : (MvPolynomial.pderiv j q).coeff (∑ i ∈ T.erase j, Finsupp.single i 1) = q.coeff (∑ i ∈ T, Finsupp.single i 1) := by
      rw [coeff_pderiv, sum_erase_add _ _ hj]
      have : (∑ i ∈ T.erase j, Finsupp.single i 1 : σ →₀ ℕ) j = 0 := by
        rw [Finsupp.finsetSum_apply]
        apply sum_eq_zero
        intro i hi
        exact Finsupp.single_eq_of_ne (ne_of_mem_erase hi).symm
      rw [this]; simp
    rw [e] at step
    rw [prod_range_succ]
    calc _ = c * gur (D + 1) * ∏ k ∈ range D, gur (k + 1) := by ring
      _ ≤ _ := step

lemma gur_prod (n : ℕ) : ∏ k ∈ range n, gur (k + 1) = (n ! : ℝ) / (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    unfold gur
    push_cast
    rw [show (n : ℝ) + 1 - 1 = n by ring, div_pow, pow_succ ((n : ℝ) + 1) n]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp

/-! ## The product of the row forms -/

/-- The product of the linear forms of the rows in S. -/
def forms (a : σ → σ → ℝ) (S : Finset σ) : MvPolynomial σ ℂ := ∏ i ∈ S, ∑ j, C (a i j : ℂ) * X j

lemma forms_good {a : σ → σ → ℝ} (a0 : ∀ i j, 0 < a i j) (S : Finset σ) : Good #S (forms a S) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : forms a ∅ = 1 := by simp [forms]
    rw [e, card_empty]
    refine ⟨fun m hm => ?_, fun m hm => ⟨1, one_pos, ?_⟩, fun w z _ => by simp⟩
    · rw [coeff_one, ite_eq_right]
      rintro rfl; simp at hm
    · rw [(Finsupp.degree_eq_zero_iff m).1 hm]; simp
  | insert i S hi ih =>
    have e : forms a (insert i S) = (∑ j, C (a i j : ℂ) * X j) * forms a S := by unfold forms; rw [prod_insert hi]
    have co : ∀ m, (forms a (insert i S)).coeff m =
        ∑ j, (a i j : ℂ) * if j ∈ m.support then (forms a S).coeff (m - Finsupp.single j 1) else 0 := by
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
          ((a i j : ℂ) * if j ∈ m.support then (forms a S).coeff (m - Finsupp.single j 1) else 0) = r := by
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
        apply sum_pos _ ⟨i, mem_univ i⟩
        intro j _
        rw [map_mul, eval_C, eval_X, show w * ((a i j : ℂ) * z j) = (a i j : ℂ) * (w * z j) by ring, Complex.re_ofReal_mul]
        exact mul_pos (a0 i j) (hz j)
      rw [c] at this; simp at this

lemma forms_val (a : σ → σ → ℝ) (x : σ → ℝ) : val (forms a univ) x = ∏ i, ∑ j, a i j * x j := by
  unfold val forms
  rw [map_prod, ← Complex.ofReal_re (∏ i, ∑ j, a i j * x j)]
  congr 1
  push_cast
  apply prod_congr rfl
  intro i _
  rw [map_sum]
  simp

/-- The capacity of a doubly stochastic matrix is at least 1. -/
lemma forms_ge {a : σ → σ → ℝ} (a0 : ∀ i j, 0 < a i j) (r : ∀ i, ∑ j, a i j = 1) (c : ∀ j, ∑ i, a i j = 1)
    {x : σ → ℝ} (x0 : ∀ i, 0 < x i) : ∏ j, x j ≤ ∏ i, ∑ j, a i j * x j := by
  calc ∏ j, x j = ∏ j, ∏ i, x j ^ a i j := by
        apply prod_congr rfl
        intro j _
        rw [← Real.rpow_sum_of_pos (x0 j), c, Real.rpow_one]
    _ = ∏ i, ∏ j, x j ^ a i j := prod_comm
    _ ≤ _ := by
        apply prod_le_prod₀
        · intro i _; exact prod_nonneg fun j _ => (Real.rpow_pos_of_pos (x0 j) _).le
        · intro i _
          exact Real.geom_mean_le_arith_mean_weighted univ (a i) x (fun j _ => (a0 i j).le) (r i) fun j _ => (x0 j).le

lemma prod_monomials (g : σ → σ →₀ ℕ) (b : σ → ℂ) (S : Finset σ) :
    ∏ i ∈ S, monomial (g i) (b i) = monomial (∑ i ∈ S, g i) (∏ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, monomial_mul_monomial]

lemma sum_single_iff (f : σ → σ) :
    (∑ i, Finsupp.single (f i) 1 : σ →₀ ℕ) = ∑ i, Finsupp.single i 1 ↔ Function.Bijective f := by
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.1
    intro j
    by_contra c
    push Not at c
    have := DFunLike.congr_fun h j
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (c i).symm, sum_eq_single j
        (fun i _ e => Finsupp.single_eq_of_ne e.symm) (fun e => absurd (mem_univ j) e), Finsupp.single_eq_same] at this
    exact absurd this (by decide)
  · intro h
    exact Equiv.sum_comp (Equiv.ofBijective f h) fun i => Finsupp.single i 1

lemma forms_coeff (a : σ → σ → ℝ) : ((forms a univ).coeff (∑ i, Finsupp.single i 1)).re = ∑ τ : Equiv.Perm σ, ∏ i, a i (τ i) := by
  classical
  have e : forms a univ = ∑ f : σ → σ, monomial (∑ i, Finsupp.single (f i) 1) (∏ i, (a i (f i) : ℂ)) := by
    unfold forms
    rw [prod_univ_sum, Fintype.piFinset_univ]
    apply sum_congr rfl
    intro f _
    rw [← prod_monomials]
    apply prod_congr rfl
    intro i _
    rw [C_mul_X_eq_monomial]
  rw [e, coeff_sum]
  simp only [coeff_monomial]
  rw [← sum_filter, Complex.re_sum]
  symm
  apply sum_bij (fun (τ : Equiv.Perm σ) _ => ⇑τ)
  · intro τ _; exact mem_filter.2 ⟨mem_univ _, ((sum_single_iff _).2 τ.bijective).symm⟩
  · intro τ _ τ' _ h; exact DFunLike.coe_injective h
  · intro f hf; exact ⟨Equiv.ofBijective f ((sum_single_iff f).1 (mem_filter.1 hf).2.symm), mem_univ _, rfl⟩
  · intro τ _; rw [← Complex.ofReal_prod, Complex.ofReal_re]

lemma positive_case {a : σ → σ → ℝ} (a0 : ∀ i j, 0 < a i j) (r : ∀ i, ∑ j, a i j = 1) (c : ∀ j, ∑ i, a i j = 1) :
    ((Fintype.card σ) ! : ℝ) / (Fintype.card σ : ℝ) ^ (Fintype.card σ) ≤ ∑ τ : Equiv.Perm σ, ∏ i, a i (τ i) := by
  have := capacity (Fintype.card σ) (univ : Finset σ) card_univ (forms a univ) (forms_good a0 univ) 1 zero_le_one
    (fun x x0 => by rw [one_mul, forms_val]; exact forms_ge a0 r c x0)
  rwa [one_mul, gur_prod, forms_coeff] at this

/-- The theorem of Egorychev and Falikman (van der Waerden's conjecture). -/
theorem falikman {a : σ → σ → ℝ} (a0 : ∀ i j, 0 ≤ a i j) (r : ∀ i, ∑ j, a i j = 1) (c : ∀ j, ∑ i, a i j = 1) :
    ((Fintype.card σ) ! : ℝ) / (Fintype.card σ : ℝ) ^ (Fintype.card σ) ≤ ∑ τ : Equiv.Perm σ, ∏ i, a i (τ i) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card σ := ⟨_, rfl⟩
  have N0 : ∀ _ : σ, 0 < N := fun i => by rw [hN]; exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  let F : ℝ → ℝ := fun ε => ∑ τ : Equiv.Perm σ, ∏ i, ((1 - ε) * a i (τ i) + ε / N)
  have cont : Continuous F := by
    apply continuous_finsetSum; intro τ _
    apply continuous_finsetProd; intro i _
    fun_prop
  have lim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 0)) := cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have F0 : F 0 = ∑ τ : Equiv.Perm σ, ∏ i, a i (τ i) := by simp [F]
  rw [← F0]
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  have line : ∀ f : σ → ℝ, σ → ∑ j, f j = 1 → ∑ j, ((1 - ε) * f j + ε / N) = 1 := by
    intro f i h
    have := N0 i
    rw [sum_add_distrib, ← mul_sum, h, sum_const, card_univ, nsmul_eq_mul, ← hN]
    field_simp; ring
  exact positive_case (a := fun i j => (1 - ε) * a i j + ε / N)
    (fun i j => add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hε.2]) (a0 i j)) (div_pos hε.1 (N0 i)))
    (fun i => line _ i (r i)) fun j => line (fun i => a i j) j (c j)

end Matching
