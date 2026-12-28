module

public import Review.LostTypicalProof.Coordinates
public import Review.LostTypesProof.Dihedral
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# Vanishing with first derivatives at random types
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes LostTypes.Dihedral

variable {r h : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- The polynomial has weight at most n. -/
def weighs (n : ℕ) (Q : MvPolynomial (Fin r) 𝕜) : Prop :=
  ∀ m ∈ Q.support, ∑ i, m i * ((i:ℕ)+2) ≤ n

/-- Only zero has weight at most n and vanishes with its first derivatives at all points z j. -/
def rigid (n : ℕ) (z : Fin h → Fin r → 𝕜) : Prop :=
  ∀ Q : MvPolynomial (Fin r) 𝕜, weighs n Q → (∀ j, MvPolynomial.eval (z j) Q = 0) →
    (∀ j i, MvPolynomial.eval (z j) (MvPolynomial.pderiv i Q) = 0) → Q = 0

/-- The exponents of weight at most n. -/
abbrev Words (r n : ℕ) := {m : Fin r →₀ ℕ // ∑ i, m i * ((i:ℕ)+2) ≤ n}

instance (r n : ℕ) : Finite (Words r n) := by
  let f : Words r n → (Fin r → Fin (n+1)) := fun m i => ⟨m.1 i, by
    have := Finset.single_le_sum (f := fun i : Fin r => m.1 i * ((i:ℕ)+2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := this.trans m.2
    have : m.1 i ≤ m.1 i * ((i:ℕ)+2) := Nat.le_mul_of_pos_right _ (by omega)
    omega⟩
  refine Finite.of_injective f fun m m' e => Subtype.ext (Finsupp.ext fun i => ?_)
  exact congrArg Fin.val (congrFun e i)

instance (r n : ℕ) : Fintype (Words r n) := Fintype.ofFinite _

theorem word_sum {n : ℕ} {Q : MvPolynomial (Fin r) 𝕜} (hQ : weighs n Q) :
    Q = ∑ m : Words r n, Q.coeff m.1 • MvPolynomial.monomial m.1 (1:𝕜) := by
  conv_lhs => rw [Q.as_sum]
  have : ∀ m : Words r n, Q.coeff m.1 • MvPolynomial.monomial m.1 (1:𝕜) =
      MvPolynomial.monomial m.1 (Q.coeff m.1) := fun m => by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  simp only [this]
  rw [← Finset.sum_subtype_of_mem (p := fun m : Fin r →₀ ℕ => ∑ i, m i * ((i:ℕ)+2) ≤ n)
    (fun m => MvPolynomial.monomial m (Q.coeff m)) hQ]
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
  have : m.1 ∉ Q.support := fun k => hm (Finset.mem_subtype.mpr k)
  rw [MvPolynomial.notMem_support_iff.mp this, map_zero]

/-- Value or derivative of the word m at the point y j. -/
def jet (n : ℕ) (y : Fin h → Fin r → 𝕜) : Matrix (Fin h × Option (Fin r)) (Words r n) 𝕜 :=
  fun x m => MvPolynomial.eval (y x.1) (x.2.elim (MvPolynomial.monomial m.1 (1:𝕜))
    fun i => MvPolynomial.pderiv i (MvPolynomial.monomial m.1 (1:𝕜)))

theorem jet_mulVec {n : ℕ} (y : Fin h → Fin r → 𝕜) (c : Words r n → 𝕜) (j : Fin h) :
    (jet n y).mulVec c (j, none) =
      MvPolynomial.eval (y j) (∑ m, c m • MvPolynomial.monomial m.1 (1:𝕜)) ∧
    ∀ i, (jet n y).mulVec c (j, some i) = MvPolynomial.eval (y j)
      (MvPolynomial.pderiv i (∑ m, c m • MvPolynomial.monomial m.1 (1:𝕜))) := by
  constructor
  · simp only [Matrix.mulVec, dotProduct, jet, Option.elim, map_sum, MvPolynomial.smul_eval]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  · intro i
    simp only [Matrix.mulVec, dotProduct, jet, Option.elim, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.map_smul, MvPolynomial.smul_eval, mul_comm]

theorem word_coeff {n : ℕ} (c : Words r n → 𝕜) (m : Words r n) :
    (∑ m, c m • MvPolynomial.monomial m.1 (1:𝕜)).coeff m.1 = c m := by
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ ne
    rw [if_neg fun k => ne (Subtype.ext k.symm)]
  · simp

theorem rigid_iff {n : ℕ} (y : Fin h → Fin r → 𝕜) :
    rigid n y ↔ ∀ c, (jet n y).mulVec c = 0 → c = 0 := by
  constructor
  · intro H c hc
    have := H (∑ m, c m • MvPolynomial.monomial m.1 (1:𝕜)) (fun m hm => by
        by_contra k
        refine MvPolynomial.mem_support_iff.mp hm ?_
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun m' _ => ?_
        rw [if_neg fun e => k (by rw [e]; exact m'.2), smul_zero])
      (fun j => by rw [← (jet_mulVec y c j).1, hc]; rfl)
      (fun j i => by rw [← (jet_mulVec y c j).2 i, hc]; rfl)
    funext m
    rw [← word_coeff c m, this]
    simp
  · intro H Q hQ h1 h2
    have e := word_sum hQ
    have := H (fun m => Q.coeff m.1) (by
      funext ⟨j, o⟩
      cases o with
      | none => rw [(jet_mulVec y _ j).1, ← e, h1]; rfl
      | some i => rw [(jet_mulVec y _ j).2 i, ← e, h2]; rfl)
    rw [e]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [congrFun this m]
    simp

/-- If one choice of points is rigid, so are all points where some nonzero polynomial does
not vanish. -/
theorem rigid_open {n : ℕ} {z : Fin h → Fin r → 𝕜} (hz : rigid n z) :
    ∃ R : MvPolynomial (Fin h × Fin r) 𝕜, R ≠ 0 ∧ ∀ y : Fin h × Fin r → 𝕜,
      MvPolynomial.eval y R ≠ 0 → rigid n fun j i => y (j, i) := by
  rw [rigid_iff] at hz
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (jet n z).mulVecLin
    (LinearMap.ker_eq_bot'.mpr hz)
  let B := LinearMap.toMatrix' L
  have hB : B * jet n z = 1 := by
    have := congrArg LinearMap.toMatrix' hL
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] at this
  let A : Matrix (Fin h × Option (Fin r)) (Words r n) (MvPolynomial (Fin h × Fin r) 𝕜) :=
    fun x m => MvPolynomial.rename (fun i => (x.1, i)) (x.2.elim (MvPolynomial.monomial m.1 (1:𝕜))
      fun i => MvPolynomial.pderiv i (MvPolynomial.monomial m.1 (1:𝕜)))
  let R := (B.map MvPolynomial.C * A).det
  have ev (y : Fin h × Fin r → 𝕜) :
      MvPolynomial.eval y R = (B * jet n fun j i => y (j, i)).det := by
    rw [RingHom.map_det]
    congr 1
    ext a c
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Matrix.map_apply, MvPolynomial.eval_C]
    congr 1
    exact MvPolynomial.eval_rename _ _ _
  refine ⟨R, fun k => ?_, fun y hy => ?_⟩
  · have := ev fun x => z x.1 x.2
    rw [k, map_zero, hB, Matrix.det_one] at this
    exact zero_ne_one this
  · rw [rigid_iff]
    intro c hc
    rw [ev] at hy
    exact Matrix.eq_zero_of_mulVec_eq_zero hy (by rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero])

variable {P : Measure (Simplex (Fin (r+1)))}

theorem rigid_real [IsProbabilityMeasure P] (hP : hasDensity P) {n : ℕ} {z : Fin h → Fin r → ℝ}
    (hz : rigid n z) : ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), rigid n fun j => place (p j).1 := by
  obtain ⟨R, hR, H⟩ := rigid_open hz
  filter_upwards [generic_place hP hR] with p hp
  exact H (fun x => place (p x.1).1 x.2) hp

theorem real {σ : Type*} (y : σ → ℝ) (U : MvPolynomial σ ℝ) :
    MvPolynomial.eval (fun x => (y x : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) U) =
      ((MvPolynomial.eval y U : ℝ) : ℂ) := by
  induction U using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem rigid_complex [IsProbabilityMeasure P] (hP : hasDensity P) {n : ℕ} {z : Fin h → Fin r → ℂ}
    (hz : rigid n z) : ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), rigid n fun j => place (p j).1 := by
  obtain ⟨R, hR, H⟩ := rigid_open hz
  let U := coef Complex.re R
  let V := coef Complex.im R
  have e : join U V = R := join_parts R
  have ev (y : Fin h × Fin r → ℝ) : MvPolynomial.eval (fun x => (y x : ℂ)) R =
      (MvPolynomial.eval y U : ℝ) + Complex.I * (MvPolynomial.eval y V : ℝ) := by
    rw [← e, join, map_add, map_mul, real y, real y, MvPolynomial.eval_C]
  have nz : ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P),
      MvPolynomial.eval (fun x : Fin h × Fin r => ((place (p x.1).1 x.2 : ℝ) : ℂ)) R ≠ 0 := by
    by_cases U0 : U = 0
    · have V0 : V ≠ 0 := by
        rintro V0
        apply hR
        rw [← e, U0, V0]
        simp [join]
      refine (generic_place hP V0).mono fun p hp k => hp ?_
      rw [ev] at k
      simpa using congrArg Complex.im k
    · refine (generic_place hP U0).mono fun p hp k => hp ?_
      rw [ev] at k
      simpa using congrArg Complex.re k
  refine nz.mono fun p hp Q hQ h1 h2 => ?_
  have := H (fun x : Fin h × Fin r => ((place (p x.1).1 x.2 : ℝ) : ℂ)) hp (MvPolynomial.map (algebraMap ℝ ℂ) Q)
    (fun m hm => hQ m (MvPolynomial.support_map_subset _ _ hm))
    (fun j => by
      rw [real (place (p j).1), h1, Complex.ofReal_zero])
    (fun j i => by
      rw [MvPolynomial.pderiv_map, real (place (p j).1), h2, Complex.ofReal_zero])
  exact MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective (by rw [this, map_zero])

end FiniteMath.LostTypical
