module

public import Review.DiagonalBoundaryProof.Cone

@[expose] public section

/-! # Gurvits' bound for two groups of columns

The bound is applied in the first group for fixed values in the second and then in the second group. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalBoundary
open Finset MvPolynomial Matching
open scoped Nat

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The derivative in all variables of T. -/
lemma derive {D : ℕ} {q : MvPolynomial σ ℂ} (hq : Good D q) (T : Finset σ) : ∀ k, #T = k → k ≤ D →
    ∃ Q : MvPolynomial σ ℂ, Good (D - k) Q ∧ ∀ m : σ →₀ ℕ, (∀ i ∈ T, m i = 0) →
      Q.coeff m = q.coeff (m + ∑ i ∈ T, Finsupp.single i 1) := by
  induction T using Finset.induction_on with
  | empty => rintro k rfl _; exact ⟨q, by simpa using hq, fun m _ => by simp⟩
  | insert j T hj ih =>
    rintro k hk hD
    rw [card_insert_of_notMem hj] at hk
    obtain ⟨Q, h1, h2⟩ := ih #T rfl (by omega)
    rw [show D - #T = D - k + 1 by omega] at h1
    refine ⟨_, h1.pderiv j, fun m hm => ?_⟩
    have mj := hm j (mem_insert_self _ _)
    rw [coeff_pderiv, mj, h2, sum_insert hj, add_assoc]
    · simp
    · intro i hi
      have : i ≠ j := fun e => hj (e ▸ hi)
      rw [Finsupp.add_apply, hm i (mem_insert_of_mem hi), Finsupp.single_eq_of_ne this, add_zero]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The monomial of all variables. -/
def ones (A : Type) [Fintype A] : A →₀ ℕ := ∑ i : A, Finsupp.single i 1

lemma ones_apply (i : A) : ones A i = 1 := by
  unfold ones; rw [Finsupp.finsetSum_apply, sum_eq_single i]
  · simp
  · intro j _ h; exact Finsupp.single_eq_of_ne h.symm
  · simp

/-- Positive values for the second group of variables. -/
def fix (y : B → ℝ) (q : MvPolynomial (A ⊕ B) ℂ) : MvPolynomial A ℂ :=
  eval₂ C (Sum.elim X fun j => C (y j : ℂ)) q

lemma fix_coeff (y : B → ℝ) (q : MvPolynomial (A ⊕ B) ℂ) : (fix y q).coeff (ones A) =
    ∑ d ∈ q.support, if ∀ i, d (Sum.inl i) = 1 then q.coeff d * ∏ j, (y j : ℂ) ^ d (Sum.inr j) else 0 := by
  unfold fix
  rw [eval₂_eq', coeff_sum]
  apply sum_congr rfl; intro d _
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have e : ∏ i : A, (X i : MvPolynomial A ℂ) ^ d (Sum.inl i) = monomial (Finsupp.equivFunOnFinite.symm fun i => d (Sum.inl i)) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]; rfl
  rw [e, show ∏ j : B, (C (y j : ℂ) : MvPolynomial A ℂ) ^ d (Sum.inr j) = C (∏ j, (y j : ℂ) ^ d (Sum.inr j)) by
      rw [map_prod]; exact prod_congr rfl fun j _ => (map_pow _ _ _).symm,
    coeff_C_mul, mul_comm (monomial _ _), coeff_C_mul, coeff_monomial]
  have : (Finsupp.equivFunOnFinite.symm (fun i => d (Sum.inl i)) = ones A) ↔ ∀ i, d (Sum.inl i) = 1 := by
    rw [DFunLike.ext_iff]; exact forall_congr' fun i => by rw [ones_apply]; rfl
  by_cases hd : ∀ i, d (Sum.inl i) = 1
  · rw [ite_eq_left (this.2 hd).symm, ite_eq_left hd, mul_one]
  · rw [ite_eq_right (fun e => hd (this.1 e.symm)), ite_eq_right hd, mul_zero, mul_zero]

lemma fix_rows (a : A ⊕ B → A ⊕ B → ℝ) (y : B → ℝ) (b0 : ∀ i j, 0 < a i j) [Nonempty A] :
    (fix y (forms a univ)).coeff (ones A) =
      (part (fun i j => a i (Sum.inl j)) (fun i => ∑ j, a i (Sum.inr j) * y j) (Fintype.card A)).coeff (ones A) := by
  have e : fix y (forms a univ) = ∏ i, ((∑ j, C (a i (Sum.inl j) : ℂ) * X j) + C ((∑ j, a i (Sum.inr j) * y j : ℝ) : ℂ)) := by
    unfold fix forms
    rw [eval₂_prod]
    apply prod_congr rfl; intro i _
    rw [eval₂_sum, Fintype.sum_sum_type]
    congr 1
    · exact sum_congr rfl fun j _ => by simp
    · push_cast; rw [map_sum]
      exact sum_congr rfl fun j _ => by simp
  have dg : (ones A).degree = Fintype.card A := by
    rw [Finsupp.degree_eq_sum]; simp [ones_apply]
  rw [e, prod_add, coeff_sum]
  unfold part
  rw [coeff_sum]
  symm
  rw [powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl; intro t _
  rw [← map_prod, mul_comm (∏ i ∈ t, _), ← Complex.ofReal_prod, coeff_C_mul]
  split_ifs with c
  · rw [coeff_C_mul]; rfl
  · have := (rows_good (a := fun i (j : A) => a i (Sum.inl j)) (fun i j => b0 _ _) t).hom (ones A) (by rw [dg]; exact fun h => c h.symm)
    unfold rows at this
    rw [coeff_C_mul]
    exact (mul_eq_zero_of_right _ this).symm

theorem two_groups [Nonempty A] {a : A ⊕ B → A ⊕ B → ℝ} (a0 : ∀ i j, 0 < a i j) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ x : A ⊕ B → ℝ, (∀ i, 0 < x i) → c * ∏ j, x j ≤
      co (fun i => ∑ j, a i (Sum.inl j) * x (Sum.inl j)) (fun i => ∑ j, a i (Sum.inr j) * x (Sum.inr j)) univ (Fintype.card A))
    [Nonempty B] :
    c * (((Fintype.card A) ! : ℝ) / (Fintype.card A : ℝ) ^ Fintype.card A) *
      (((Fintype.card B) ! : ℝ) / (Fintype.card B : ℝ) ^ Fintype.card B) ≤ ∑ τ : Equiv.Perm (A ⊕ B), ∏ i, a i (τ i) := by
  set s := Fintype.card A with hs
  set t := Fintype.card B with ht
  have cS : Fintype.card (A ⊕ B) = s + t := Fintype.card_sum
  set q := forms a univ with hq
  have gq : Good (s + t) q := by rw [← cS, ← card_univ]; exact forms_good a0 univ
  set TA : Finset (A ⊕ B) := univ.map Function.Embedding.inl with hTA
  set TB : Finset (A ⊕ B) := univ.map Function.Embedding.inr with hTB
  obtain ⟨Q, Q1, Q2⟩ := derive gq TA s (by rw [hTA, card_map, card_univ]) (by omega)
  rw [Nat.add_sub_cancel_left] at Q1
  have g0 : 0 ≤ (s ! : ℝ) / (s : ℝ) ^ s := by positivity
  have sA : ∑ i ∈ TA, (Finsupp.single i 1 : A ⊕ B →₀ ℕ) = ∑ i : A, Finsupp.single (Sum.inl i) 1 := by rw [hTA, sum_map]; rfl
  have sB : ∑ i ∈ TB, (Finsupp.single i 1 : A ⊕ B →₀ ℕ) = ∑ i : B, Finsupp.single (Sum.inr i) 1 := by rw [hTB, sum_map]; rfl
  have uA : ∀ i : A, (∑ i : A, Finsupp.single (Sum.inl i) 1 : A ⊕ B →₀ ℕ) (Sum.inl i) = 1 := by
    intro i; rw [Finsupp.finsetSum_apply, sum_eq_single i]
    · simp
    · intro j _ h; exact Finsupp.single_eq_of_ne fun e => h (Sum.inl_injective e).symm
    · simp
  have uB : ∀ i : B, (∑ i : A, Finsupp.single (Sum.inl i) 1 : A ⊕ B →₀ ℕ) (Sum.inr i) = 0 := by
    intro i; rw [Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by simp)
  have cap := capacity t TB (by rw [hTB, card_map, card_univ]) Q Q1 (c * ((s ! : ℝ) / (s : ℝ) ^ s)) (mul_nonneg c0 g0) (by
    intro x x0
    set y : B → ℝ := fun j => x (Sum.inr j) with hy
    have b0 : ∀ i, 0 < ∑ j, a i (Sum.inr j) * y j := fun i => sum_pos (fun j _ => mul_pos (a0 _ _) (x0 _)) univ_nonempty
    have P0 : 0 < ∏ j, y j := prod_pos fun j _ => x0 _
    have gp := part_good (a := fun i (j : A) => a i (Sum.inl j)) (fun i j => a0 _ _) b0 (s := s) (by rw [cS]; omega)
    have cp := capacity s (univ : Finset A) card_univ _ gp (c * ∏ j, y j) (mul_nonneg c0 P0.le) (by
      intro z z0
      rw [part_val]
      have := h (Sum.elim z y) (by rintro (i | i); exacts [z0 i, x0 _])
      rw [Fintype.prod_sum_type] at this
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      linarith)
    rw [gur_prod, show (∑ i : A, Finsupp.single i 1 : A →₀ ℕ) = ones A from rfl, ← fix_rows a y a0, fix_coeff] at cp
    have le : (∑ d ∈ q.support, if ∀ i, d (Sum.inl i) = 1 then q.coeff d * ∏ j, (y j : ℂ) ^ d (Sum.inr j) else 0).re ≤ Matching.val Q x := by
      unfold Matching.val
      rw [eval_eq', ← sum_filter, Complex.re_sum, Complex.re_sum]
      have real : ∀ m, ∃ r : ℝ, 0 ≤ r ∧ Q.coeff m = r := by
        intro m
        by_cases hm : m.degree = t
        · obtain ⟨r, r0, hr⟩ := Q1.pos m hm; exact ⟨r, r0.le, hr⟩
        · exact ⟨0, le_rfl, by rw [Q1.hom m hm]; simp⟩
      have nn : ∀ m, 0 ≤ (Q.coeff m * ∏ i, (x i : ℂ) ^ m i).re := by
        intro m
        obtain ⟨r, r0, hr⟩ := real m
        rw [hr, Complex.re_ofReal_mul]
        have : ∏ i, (x i : ℂ) ^ m i = ((∏ i, x i ^ m i : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
        exact mul_nonneg r0 (prod_nonneg fun i _ => pow_nonneg (x0 i).le _)
      set o : A ⊕ B →₀ ℕ := ∑ i : A, Finsupp.single (Sum.inl i) 1 with ho
      have back : ∀ d : A ⊕ B →₀ ℕ, (∀ i, d (Sum.inl i) = 1) → d - o + o = d := by
        intro d hd; ext i
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        rcases i with i | i
        · rw [uA, hd]
        · rw [uB]; simp
      have zero : ∀ d : A ⊕ B →₀ ℕ, (∀ i, d (Sum.inl i) = 1) → ∀ i ∈ TA, (d - o) i = 0 := by
        intro d hd i hi
        obtain ⟨i, -, rfl⟩ := mem_map.1 hi
        rw [Finsupp.tsub_apply]
        change d (Sum.inl i) - o (Sum.inl i) = 0
        rw [uA, hd]
      have co : ∀ d : A ⊕ B →₀ ℕ, (∀ i, d (Sum.inl i) = 1) → Q.coeff (d - o) = q.coeff d := by
        intro d hd; rw [Q2 _ (zero d hd), sA, back d hd]
      calc _ = ∑ d ∈ (q.support.filter fun d => ∀ i, d (Sum.inl i) = 1).image (fun d => d - o),
            (Q.coeff d * ∏ i, (x i : ℂ) ^ d i).re := by
            rw [sum_image]
            · apply sum_congr rfl; intro d hd
              have hd := (mem_filter.1 hd).2
              rw [co d hd, Fintype.prod_sum_type]
              congr 2
              have one : ∏ i : A, (x (Sum.inl i) : ℂ) ^ (d - o) (Sum.inl i) = 1 := by
                apply prod_eq_one; intro i _
                rw [Finsupp.tsub_apply, uA, hd]; simp
              rw [one, one_mul]
              apply prod_congr rfl; intro j _
              rw [Finsupp.tsub_apply, uB]; rfl
            · intro d hd d' hd' e
              rw [← back d (mem_filter.1 (mem_coe.1 hd)).2, ← back d' (mem_filter.1 (mem_coe.1 hd')).2]
              exact congrArg (· + o) e
        _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro m hm
              obtain ⟨d, hd, rfl⟩ := mem_image.1 hm
              obtain ⟨d1, d2⟩ := mem_filter.1 hd
              rw [mem_support_iff, co d d2]; exact mem_support_iff.1 d1
            · intro m _ _; exact nn m
    refine le_trans (le_of_eq ?_) (cp.trans le)
    rw [hTB, prod_map]
    change _ * ∏ j, y j = _
    ring)
  rw [← forms_coeff]
  rw [gur_prod, Q2] at cap
  · refine cap.trans (le_of_eq ?_)
    congr 2
    rw [sA, sB, Fintype.sum_sum_type, add_comm]
  · intro i hi
    obtain ⟨i, -, rfl⟩ := mem_map.1 hi
    rw [sB, Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by simp)

end DiagonalBoundary
