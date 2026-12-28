module

public import Review.LostTypicalProof.PartFour
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# The variety given by all monomials of bounded weight
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

/-- The vectors at which all polynomials of I vanish. -/
def cone {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ)) : Set (Fin N → ℂ) :=
  {x | ∀ p ∈ I, MvPolynomial.eval x p = 0}

/-- The generalized trisecant lemma. -/
def TrisecantLemma : Prop :=
  ∀ (N d n : ℕ) (I : Ideal (MvPolynomial (Fin N) ℂ)), I.IsPrime →
    (∀ p ∈ I, ∀ k, MvPolynomial.homogeneousComponent k p ∈ I) →
    (∀ c : Fin N → ℂ, (∀ x ∈ cone I, ∑ k, c k * x k = 0) → c = 0) →
    Algebra.trdeg ℂ (MvPolynomial (Fin N) ℂ ⧸ I) = ((d+1 : ℕ) : Cardinal) →
    0 < n → n + d < N →
    ∃ R : MvPolynomial (Fin n × Fin N) ℂ,
      (∃ v : Fin n → Fin N → ℂ, (∀ j, v j ∈ cone I) ∧
        MvPolynomial.eval (fun x => v x.1 x.2) R ≠ 0) ∧
      ∀ v : Fin n → Fin N → ℂ, (∀ j, v j ∈ cone I) →
        MvPolynomial.eval (fun x => v x.1 x.2) R ≠ 0 →
        ∀ x ∈ cone I, x ∈ Submodule.span ℂ (Set.range v) → ∃ j, ∃ c : ℂ, x = c • v j

variable {r d : ℕ}

abbrev total (r d : ℕ) : ℕ := Fintype.card (Words r d)

def word (k : Fin (total r d)) : Words r d := (Fintype.equivFin (Words r d)).symm k

/-- The list of all monomials of weight at most d, times t. -/
def point (d : ℕ) (t : ℂ) (y : Fin r → ℂ) : Fin (total r d) → ℂ :=
  fun k => t * MvPolynomial.eval y (MvPolynomial.monomial (word k).1 (1:ℂ))

def param (r d : ℕ) : MvPolynomial (Fin (total r d)) ℂ →ₐ[ℂ] MvPolynomial (Option (Fin r)) ℂ :=
  MvPolynomial.aeval fun k => MvPolynomial.X none *
    MvPolynomial.rename some (MvPolynomial.monomial (word k).1 (1:ℂ))

theorem eval_param (z : Option (Fin r) → ℂ) (p : MvPolynomial (Fin (total r d)) ℂ) :
    MvPolynomial.eval z (param r d p) = MvPolynomial.eval (point d (z none) (z ∘ some)) p := by
  rw [param, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext k
  rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, point]
  rfl

abbrev ideal (r d : ℕ) : Ideal (MvPolynomial (Fin (total r d)) ℂ) :=
  RingHom.ker (param r d : MvPolynomial (Fin (total r d)) ℂ →+* MvPolynomial (Option (Fin r)) ℂ)

theorem ideal_vanish {p : MvPolynomial (Fin (total r d)) ℂ} (hp : p ∈ ideal r d) (t : ℂ)
    (y : Fin r → ℂ) : MvPolynomial.eval (point d t y) p = 0 := by
  have := eval_param (fun o => o.elim t y) p
  rw [show param r d p = 0 from hp, map_zero] at this
  exact this.symm

theorem zero_off {σ : Type*} {p : MvPolynomial σ ℂ} (o : σ)
    (h : ∀ z : σ → ℂ, z o ≠ 0 → MvPolynomial.eval z p = 0) : p = 0 := by
  have : p * MvPolynomial.X o = 0 := MvPolynomial.funext fun z => by
    rw [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases k : z o = 0
    · rw [k, mul_zero]
    · rw [h z k, zero_mul]
  exact (mul_eq_zero.mp this).resolve_right (MvPolynomial.X_ne_zero o)

theorem ideal_mem {p : MvPolynomial (Fin (total r d)) ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → ∀ y, MvPolynomial.eval (point d t y) p = 0) : p ∈ ideal r d := by
  change param r d p = 0
  exact zero_off none fun z hz => by rw [eval_param]; exact h _ hz _

theorem point_cone (t : ℂ) (y : Fin r → ℂ) : point d t y ∈ cone (ideal r d) :=
  fun _ hp => ideal_vanish hp t y

theorem ideal_homogeneous {p : MvPolynomial (Fin (total r d)) ℂ} (hp : p ∈ ideal r d) (k : ℕ) :
    MvPolynomial.homogeneousComponent k p ∈ ideal r d := by
  refine ideal_mem fun t _ y => ?_
  let a (i : ℕ) : ℂ := MvPolynomial.eval (point d t y) (MvPolynomial.homogeneousComponent i p)
  let q : Polynomial ℂ := ∑ i ∈ range (p.totalDegree+1), Polynomial.monomial i (a i)
  have q0 : q = 0 := Polynomial.funext fun s => by
    have e := ideal_vanish hp (s*t) y
    have sm : point d (s*t) y = s • point d t y := by
      funext k; simp only [point, Pi.smul_apply, smul_eq_mul]; ring
    rw [sm] at e
    conv_lhs at e => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum] at e
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, (MvPolynomial.homogeneousComponent_isHomogeneous i p).eval_smul,
      mul_comm]
  by_cases hk : k < p.totalDegree + 1
  · have := congrArg (fun q : Polynomial ℂ => q.coeff k) q0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finsupp.single_apply] at this
    rwa [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hk)] at this
  · rw [MvPolynomial.homogeneousComponent_eq_zero k p (by omega), map_zero]

theorem ideal_nondegenerate (c : Fin (total r d) → ℂ)
    (h : ∀ x ∈ cone (ideal r d), ∑ k, c k * x k = 0) : c = 0 := by
  have z : ∑ m : Words r d, c (Fintype.equivFin _ m) • MvPolynomial.monomial m.1 (1:ℂ) = 0 := by
    refine MvPolynomial.funext fun y => ?_
    have := h _ (point_cone 1 y)
    rw [map_zero, ← this, map_sum]
    refine Fintype.sum_equiv (Fintype.equivFin _) _ _ fun m => ?_
    simp [point, word]
  funext k
  have := word_coeff (fun m : Words r d => c (Fintype.equivFin _ m)) (word k)
  rw [z] at this
  simpa [word] using this.symm

/-- The word 1 and the words e₂, ..., e_b. -/
def basic (hd : r + 1 ≤ d) (o : Option (Fin r)) : Fin (total r d) :=
  Fintype.equivFin (Words r d) (o.elim ⟨0, by simp⟩ fun i => ⟨Finsupp.single i 1, by
    have := i.2
    simp [Finsupp.single_apply]; omega⟩)

theorem point_none (hd : r + 1 ≤ d) (t : ℂ) (y : Fin r → ℂ) :
    point d t y (basic hd none) = t := by
  simp [point, basic, word]

theorem point_some (hd : r + 1 ≤ d) (t : ℂ) (y : Fin r → ℂ) (i : Fin r) :
    point d t y (basic hd (some i)) = t * y i := by
  simp [point, basic, word, MvPolynomial.eval_monomial, Finsupp.prod_single_index]

theorem ideal_dimension (hd : r + 1 ≤ d) :
    Algebra.trdeg ℂ (MvPolynomial (Fin (total r d)) ℂ ⧸ ideal r d) = ((r+1 : ℕ) : Cardinal) := by
  refine le_antisymm ?_ ?_
  · have := trdeg_le_of_injective (Ideal.kerLiftAlg (param r d))
      (Ideal.kerLiftAlg_injective (param r d))
    refine this.trans (le_of_eq ?_)
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  · let x (o : Option (Fin r)) : MvPolynomial (Fin (total r d)) ℂ ⧸ ideal r d :=
      Ideal.Quotient.mkₐ ℂ (ideal r d) (MvPolynomial.X (basic hd o))
    have ind : AlgebraicIndependent ℂ x := by
      rw [algebraicIndependent_iff]
      intro Q hQ
      have e : MvPolynomial.aeval x Q = Ideal.Quotient.mkₐ ℂ (ideal r d)
          (MvPolynomial.aeval (fun o => MvPolynomial.X (basic hd o)) Q) := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rw [e] at hQ
      have hQ' := Ideal.Quotient.eq_zero_iff_mem.mp hQ
      refine zero_off none fun z hz => ?_
      have := ideal_vanish hQ' (z none) fun i => (z none)⁻¹ * z (some i)
      rw [← this, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
      simp only [RingHom.coe_coe]
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 2
      funext o
      rw [MvPolynomial.aeval_X]
      cases o with
      | none => rw [point_none]
      | some i => rw [point_some, mul_inv_cancel_left₀ hz]
    have := ind.cardinalMk_le_trdeg
    simpa using this

end FiniteMath.LostTypical
