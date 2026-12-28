module

public import Review.BlocksChamberProof.Main
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Basic

set_option linter.unusedSectionVars false
@[expose] public section

/-! # From the generating reflections to all reflections -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace ChangingBlocks
namespace Mirrors

variable {d : ℕ}

/-- The value of a polynomial at a point. -/
def val (P : MvPolynomial (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i => y i) P

theorem val_add (P Q : MvPolynomial (Fin d) ℝ) (y) : val (P + Q) y = val P y + val Q y := by
  simp [val]

theorem poly_ext {P Q : MvPolynomial (Fin d) ℝ} (h : ∀ y, val P y = val Q y) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  exact h (WithLp.toLp 2 x)

/-- A polynomial after a linear map is a polynomial of the same degree. -/
theorem exists_comp {n : ℕ} (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ n)
    (g : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ n ∧ ∀ y, val Q y = val P (g y) := by
  let l : Fin d → MvPolynomial (Fin d) ℝ := fun i =>
    ∑ j, MvPolynomial.C (g (EuclideanSpace.single j 1) i) * MvPolynomial.X j
  have el : ∀ i (y : EuclideanSpace ℝ (Fin d)), MvPolynomial.eval (fun i => y i) (l i) = g y i := by
    intro i y
    have : y = ∑ j, y j • EuclideanSpace.single j (1:ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this, map_sum]
    simp [l, mul_comm]
  have dl : ∀ i, (l i).totalDegree ≤ 1 := by
    intro i
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X j).le
  refine ⟨∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * ∏ i, l i ^ m i, ?_, fun y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have h1 : ∑ i, (l i ^ m i).totalDegree ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m i) (dl i)
    refine h1.trans (le_trans ?_ hP)
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  · unfold val
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.eval_eq' (fun i => (g y) i) P]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [el]

/-- The sign of an orthogonal map. -/
def sgn (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.det (g.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

theorem sgn_mul (g h : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sgn (g * h) = sgn g * sgn h := by
  unfold sgn
  rw [← LinearMap.det_comp]
  rfl

theorem sgn_one : sgn (1 : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
  unfold sgn
  exact LinearMap.det_id

theorem sgn_mirror {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) : sgn (mirror a) = -1 := by
  have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ a)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton ha, pow_one] at this
  exact this

theorem mirror_twice (a y : EuclideanSpace ℝ (Fin d)) : mirror a (mirror a y) = y :=
  Submodule.reflection_reflection _ y

theorem mirror_mul (a : EuclideanSpace ℝ (Fin d)) : mirror a * mirror a = 1 := by
  ext1 y; exact mirror_twice a y

/-- L is zero on the polynomials of degree at most n that the reflection leaves unchanged. -/
def kills (n : ℕ) (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (a : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n → (∀ y, val P (mirror a y) = val P y) → L P = 0

theorem kills_all {n : ℕ} {L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h0 : ∀ a ∈ S, a ≠ 0) (h : ∀ a ∈ S, kills n L a)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (mem : mirror a ∈ Subgroup.closure (mirror '' S)) :
    kills n L a := by
  have odd : ∀ g ∈ Subgroup.closure (mirror '' S), ∀ P Q : MvPolynomial (Fin d) ℝ,
      P.totalDegree ≤ n → Q.totalDegree ≤ n → (∀ y, val Q y = val P (g y)) →
      L Q = sgn g * L P := by
    have step : ∀ x ∈ S, ∀ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (∀ P Q : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n →
          (∀ y, val Q y = val P (g y)) → L Q = sgn g * L P) →
        ∀ P Q : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n →
          (∀ y, val Q y = val P ((mirror x * g) y)) → L Q = sgn (mirror x * g) * L P := by
      intro x hx g ih P Q dP dQ e
      obtain ⟨R, dR, eR⟩ := exists_comp P dP (mirror x).toLinearEquiv.toLinearMap
      have eR : ∀ y, val R y = val P (mirror x y) := eR
      have h1 := ih R Q dR dQ fun y => by rw [e, eR]; rfl
      have h2 := h x hx (P + R) ((MvPolynomial.totalDegree_add _ _).trans (max_le dP dR))
        fun y => by rw [val_add, val_add, eR, eR, mirror_twice, add_comm]
      rw [map_add] at h2
      rw [h1, sgn_mul, sgn_mirror (h0 x hx)]
      linear_combination sgn g * h2
    intro g hg
    induction hg using Subgroup.closure_induction_left with
    | one =>
      intro P Q _ _ e
      rw [sgn_one, one_mul]
      exact congrArg L (poly_ext e)
    | mul_left x hx y _ ih =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact step a ha y ih
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [inv_eq_of_mul_eq_one_left (mirror_mul a)]
      exact step a ha y ih
  intro P dP inv
  have := odd _ mem P P dP dP fun y => (inv y).symm
  rw [sgn_mirror ha] at this
  linarith

/-! ## Infinitely many mirrors -/

/-- A polynomial that vanishes on infinitely many hyperplanes through 0 is 0. -/
theorem zero_of_mirrors {A : Set (EuclideanSpace ℝ (Fin d))} (inf : A.Infinite)
    (unit : ∀ a ∈ A, ‖a‖ = 1) (neg : ∀ a ∈ A, -a ∈ A) (Q : MvPolynomial (Fin d) ℝ)
    (h : ∀ a ∈ A, ∀ v, ⟪a, v⟫_ℝ = 0 → val Q v = 0) : Q = 0 := by
  by_contra ne
  obtain ⟨u, hu⟩ : ∃ u, val Q u ≠ 0 := by
    by_contra k
    push Not at k
    exact ne (poly_ext fun y => by rw [k y]; simp [val])
  have off : ∀ a ∈ A, ⟪a, u⟫_ℝ ≠ 0 := fun a ha k => hu (h a ha u k)
  have inf' : {a ∈ A | 0 < ⟪a, u⟫_ℝ}.Infinite := by
    intro fin
    refine inf ((fin.union (fin.image fun a => -a)).subset fun a ha => ?_)
    rcases lt_or_gt_of_ne (off a ha) with k | k
    · exact Or.inr ⟨-a, ⟨neg a ha, by rw [inner_neg_left]; linarith⟩, neg_neg a⟩
    · exact Or.inl ⟨ha, k⟩
  obtain ⟨T, hT, cT⟩ := inf'.exists_subset_card_eq (Q.totalDegree + 1)
  have mT : ∀ a ∈ T, a ∈ A ∧ 0 < ⟪a, u⟫_ℝ := fun a ha => hT ha
  -- a line through u that crosses the mirrors at different points
  let V : Finset (EuclideanSpace ℝ (Fin d)) := T ∪ ((T ×ˢ T).filter fun p => p.1 ≠ p.2).image
    fun p => ⟪p.1, u⟫_ℝ • p.2 - ⟪p.2, u⟫_ℝ • p.1
  obtain ⟨w, hw⟩ := exists_off V (by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · intro e
      have := unit v (mT v hv).1
      rw [e, norm_zero] at this
      norm_num at this
    · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hp, nab⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      intro e
      have e : ⟪a, u⟫_ℝ • b = ⟪b, u⟫_ℝ • a := sub_eq_zero.mp e
      have pa := (mT a ha).2
      have pb := (mT b hb).2
      have en := congrArg norm e
      rw [norm_smul, norm_smul, unit a (mT a ha).1, unit b (mT b hb).1, mul_one, mul_one,
        Real.norm_of_nonneg pa.le, Real.norm_of_nonneg pb.le] at en
      rw [en] at e
      exact nab (smul_right_injective _ pb.ne' e).symm)
  let t : EuclideanSpace ℝ (Fin d) → ℝ := fun a => -(⟪a, u⟫_ℝ / ⟪a, w⟫_ℝ)
  have wa : ∀ a ∈ T, ⟪a, w⟫_ℝ ≠ 0 := fun a ha => hw a (Finset.mem_union_left _ ha)
  have inj : Set.InjOn t T := by
    intro a ha b hb e
    by_contra nab
    refine hw _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, nab⟩, rfl⟩)) ?_
    have := neg_injective e
    rw [div_eq_div_iff (wa a ha) (wa b hb)] at this
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    linarith
  let q : Polynomial ℝ := MvPolynomial.aeval
    (fun i => Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) Q
  have eq : ∀ s, q.eval s = val Q (u + s • w) := by
    intro s
    have : (Polynomial.evalRingHom s) q = _ := MvPolynomial.map_aeval _ (Polynomial.evalRingHom s) Q
    change (Polynomial.evalRingHom s) q = _
    rw [this]
    have c : (Polynomial.evalRingHom s).comp (algebraMap ℝ (Polynomial ℝ)) = RingHom.id ℝ := by
      ext x; simp
    rw [c]
    unfold val MvPolynomial.eval
    congr 2
    funext i
    change (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X).eval s = u i + s * w i
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm]
  have dq : q.natDegree ≤ Q.totalDegree := by
    have := MvPolynomial.aeval_natDegree_le (m := Q.totalDegree) (n := 1) Q le_rfl
      (fun i => Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) fun i => by
        rw [add_comm]; exact Polynomial.natDegree_linear_le
    rwa [mul_one] at this
  have zq : q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (T.image t) ?_ ?_
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      rw [eq]
      refine h a (mT a ha).1 _ ?_
      rw [inner_add_right, inner_smul_right]
      have := wa a ha
      simp only [t]
      field_simp
      ring
    · rw [Finset.card_image_of_injOn inj, cT]; omega
  have := eq 0
  rw [zq, Polynomial.eval_zero, zero_smul, add_zero] at this
  exact hu this.symm

/-- A functional killed by infinitely many mirrors is zero. -/
theorem kills_infinite {n : ℕ} {L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (inf : A.Infinite) (unit : ∀ a ∈ A, ‖a‖ = 1)
    (neg : ∀ a ∈ A, -a ∈ A) (h : ∀ a ∈ A, kills n L a) (P : MvPolynomial (Fin d) ℝ)
    (hP : P.totalDegree ≤ n) : L P = 0 := by
  have mono : ∀ m : Fin d → ℕ, ∑ i, m i ≤ n → L (∏ i, MvPolynomial.X i ^ m i) = 0 := by
    intro m hm
    set k := ∑ i, m i with hk
    let f : (Fin d → ℕ) → ℝ := fun e =>
      (Nat.multinomial univ e : ℝ) * L (∏ i, MvPolynomial.X i ^ e i)
    let Q : MvPolynomial (Fin d) ℝ := ∑ e ∈ piAntidiag univ k,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (f e)
    have ev : ∀ v : EuclideanSpace ℝ (Fin d), val Q v =
        L ((∑ i, MvPolynomial.C (v i) * MvPolynomial.X i) ^ k) := by
      intro v
      rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
      unfold val
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have : (Nat.multinomial univ e : MvPolynomial (Fin d) ℝ) *
          ∏ i, (MvPolynomial.C (v i) * MvPolynomial.X i) ^ e i =
          ((Nat.multinomial univ e : ℝ) * ∏ i, v i ^ e i) • ∏ i, MvPolynomial.X i ^ e i := by
        simp only [mul_pow, Finset.prod_mul_distrib, MvPolynomial.smul_eq_C_mul, map_mul, map_prod,
          map_pow, map_natCast]
        ring
      rw [this, map_smul, smul_eq_mul]
      simp only [f, Finsupp.equivFunOnFinite_symm_apply_apply]
      ring
    have zero : Q = 0 := by
      refine zero_of_mirrors inf unit neg Q fun a ha v hv => ?_
      rw [ev]
      refine h a ha _ ?_ ?_
      · refine (MvPolynomial.totalDegree_pow _ _).trans (le_trans ?_ hm)
        refine (Nat.mul_le_mul_left k (?_ : _ ≤ 1)).trans (mul_one k).le
        refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_X j).le
      · have lin : ∀ y : EuclideanSpace ℝ (Fin d),
            val ((∑ i, MvPolynomial.C (v i) * MvPolynomial.X i) ^ k) y = ⟪v, y⟫_ℝ ^ k := by
          intro y
          unfold val
          simp [PiLp.inner_apply, mul_comm]
        intro y
        rw [lin, lin, mirror_apply (unit a ha), inner_sub_right, inner_smul_right,
          real_inner_comm a v, hv, mul_zero, sub_zero]
    have c := congrArg (fun R : MvPolynomial (Fin d) ℝ => R.coeff (Finsupp.equivFunOnFinite.symm m)) zero
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
      FunLike.coe_zero, Pi.zero_apply, EmbeddingLike.apply_eq_iff_eq] at c
    rw [Finset.sum_ite_eq (piAntidiag univ k) m f, ite_eq_left (by simp [hk])] at c
    refine (mul_eq_zero.mp c).resolve_left ?_
    exact_mod_cast (Nat.multinomial_pos _ _).ne'
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have e : MvPolynomial.monomial m (P.coeff m) = (P.coeff m) • ∏ i, MvPolynomial.X i ^ m i := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [e, map_smul, mono, smul_zero]
  have := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  exact this.trans hP

end Mirrors
end ChangingBlocks
