module

public import FiniteMath.ExactWalk.EqualityBase

@[expose] public section

/-!
# Equality for independent pairs of columns

Linear independence turns the return equation into a separate scalar
constraint on each pair. The remaining columns are zero and their
coordinates integrate to one. This computation also works for signed
weights, so the identity holds for every real value of the parameter.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N D : Type} [Fintype I] {A : Matrix N I ℚ}

/-- A choice of orientation for each pair turns the vector equation into
one vanishing scalar coefficient for each independent representative. -/
private lemma pair_constraints (h : Paired A) :
    ∃ (e : Fin A.rank × Bool ↪ I) (s : Fin A.rank → ℚ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ x : I → ℚ, A.mulVec x = 0 ↔
        ∀ i, s i * x (e (i, true)) + x (e (i, false)) = 0 := by
  obtain ⟨e, hi, hp, hz⟩ := h
  have horient (i : Fin A.rank) :
      ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ A.col (e (i, true)) = s • A.col (e (i, false)) := by
    rcases hp i with he | he
    · exact ⟨1, Or.inl rfl, by rw [one_smul, he]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul, he]⟩
  choose s hs hc using horient
  refine ⟨e, s, hs, fun x => ?_⟩
  let coeff := fun i => s i * x (e (i, true)) + x (e (i, false))
  have heq : A.mulVec x = ∑ i, coeff i • A.col (e (i, false)) := by
    calc
      _ = ∑ j, x j • A.col j := by
        funext a
        simp only [mulVec, dotProduct, Fintype.sum_apply, Pi.smul_apply, col_apply,
          smul_eq_mul, mul_comm]
      _ = ∑ j, x (e j) • A.col (e j) := by
        symm
        exact Fintype.sum_of_injective e e.injective _ _ (fun j hj => by
          rw [hz j hj, smul_zero]) (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool, hc, smul_smul, mul_comm]
        exact (add_smul _ _ _).symm
  rw [heq]
  exact ⟨fun hzero => Fintype.linearIndependent_iff.mp hi coeff hzero,
    fun hc' => sum_eq_zero fun i _ => by rw [show coeff i = 0 from hc' i, zero_smul]⟩

private lemma split_product_sum {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (E : U ≃ V × W) (F : V → ℝ) (G : W → ℝ) :
    (∑ u, F (E u).1 * G (E u).2) = (∑ v, F v) * ∑ w, G w := by
  refine (E.sum_comp (fun y => F y.1 * G y.2)).trans ?_
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [← mul_sum]

private def pairTerm (v : D → ℤ) (w : D → ℝ) (s : ℚ) (y : D × D) : ℝ :=
  w y.2 * w y.1 * (if s * (v y.2 : ℚ) + (v y.1 : ℚ) = 0 then 1 else 0)

variable [Fintype D]

/-- Tensorize the one-pair calculation over a paired matrix. -/
private lemma pair_factorization (h : Paired A) (v : D → ℤ) (w : D → ℝ)
    (hw : ∑ x, w x = 1) (a : ℝ)
    (ha : ∀ s : ℚ, s = 1 ∨ s = -1 → ∑ y, pairTerm v w s y = a) :
    (∑ x : I → D, (∏ i, w (x i)) *
      (if A.mulVec (fun i => (v (x i) : ℚ)) = 0 then 1 else 0)) = a ^ A.rank := by
  obtain ⟨e, s, hs, he⟩ := pair_constraints h
  let R : Set I := (Set.range e)ᶜ
  let idx : (Fin A.rank × Bool) ⊕ R ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl R)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let pair := (Equiv.curry (Fin A.rank) Bool D).trans
    (Equiv.arrowCongr (Equiv.refl (Fin A.rank)) (Equiv.boolArrowEquivProd D))
  let E : (I → D) ≃ ((Fin A.rank → D × D) × (R → D)) :=
    ((Equiv.arrowCongr idx.symm (Equiv.refl D)).trans
      (Equiv.sumArrowEquivProdArrow _ _ D)).trans
      (Equiv.prodCongr pair (Equiv.refl _))
  let F (y : Fin A.rank → D × D) := ∏ i, pairTerm v w (s i) (y i)
  let G (z : R → D) := ∏ i, w (z i)
  have hG : (∑ z, G z) = 1 := by
    unfold G
    rw [← Fintype.prod_sum (fun _ : R => w)]
    simp only [hw, prod_const_one]
  have hF : (∑ y, F y) = a ^ A.rank := by
    unfold F
    rw [← Fintype.prod_sum (fun i => pairTerm v w (s i))]
    simp only [fun i => ha (s i) (hs i), prod_const, card_univ, Fintype.card_fin]
  have hind (x : I → D) :
      (if A.mulVec (fun i => (v (x i) : ℚ)) = 0 then (1 : ℝ) else 0) =
        ∏ i, if s i * (v (x (e (i, true))) : ℚ) + (v (x (e (i, false))) : ℚ) = 0
          then 1 else 0 := by
    rw [he]
    split
    · next hzero => simp [hzero]
    · next hn =>
      obtain ⟨i, hi⟩ := not_forall.mp hn
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  calc
    _ = ∑ x : I → D, F (E x).1 * G (E x).2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← idx.prod_comp (fun i => w (x i)), Fintype.prod_sum_type, Fintype.prod_prod_type,
        hind, mul_right_comm]
      refine congrArg (fun z => z * G (E x).2) ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_bool]
      rfl
    _ = (∑ y, F y) * ∑ z, G z := split_product_sum E F G
    _ = _ := by rw [hG, mul_one, hF]

private lemma sum_bits (f : Bit → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
private lemma negative_bit : sign 0 = -1 := by decide
private lemma positive_bit : sign 1 = 1 := by decide

/-- Each pair imposes exactly one fair-bit constraint. -/
theorem Paired.signMass_eq (h : Paired A) : signMass A 0 = (1 / 2 : ℝ) ^ A.rank := by
  calc
    _ = ∑ x : I → Bit, (∏ _ : I, (1 / 2 : ℝ)) *
        (if A.mulVec (fun i => (sign (x i) : ℚ)) = 0 then 1 else 0) := by
      rw [signMass, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_const, card_univ, div_pow, one_pow]
      ring
    _ = _ := by
      refine pair_factorization h sign (fun _ => 1 / 2) ?_ _ ?_
      · rw [sum_bits]
        norm_num
      · intro s hs
        rw [Fintype.sum_prod_type]
        rcases hs with rfl | rfl <;>
          norm_num [sum_bits, pairTerm, negative_bit, positive_bit]

/-- Either orientation of a pair has the same lazy return weight. -/
theorem Paired.lazyMass_eq (h : Paired A) (p : ℝ) :
    lazyMass p A = (1 - 4*p + 6*p^2) ^ A.rank := by
  refine pair_factorization h jump (weight p) ?_ _ ?_
  · simp only [Step, Fintype.sum_option, sum_bits, weight]
    ring
  · intro s hs
    rw [Fintype.sum_prod_type]
    rcases hs with rfl | rfl <;>
      norm_num [Step, Fintype.sum_option, sum_bits, pairTerm, jump, weight, negative_bit,
        positive_bit] <;> ring

/-- Independent pairs attain equality at the zero target for every real p. -/
theorem Paired.comparison_eq (h : Paired A) (p : ℝ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * signMass A 0 = lazyMass p A := by
  rw [h.signMass_eq, h.lazyMass_eq, ← mul_pow]
  congr 1
  ring

end LazyWalk.Exact
