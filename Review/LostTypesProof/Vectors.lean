module

public import Review.LostTypesProof.Reflections
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-!
# Several vectors up to one orthogonal map
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Matrix
namespace LostOrbits

variable {k d : ℕ}

/-- One orthogonal matrix acts on all k vectors. -/
def rotations (k d : ℕ) : Subgroup ((Fin k × Fin d → ℝ) ≃ₗ[ℝ] (Fin k × Fin d → ℝ)) where
  carrier := {L | ∃ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ * M = 1 ∧ M * Mᵀ = 1 ∧
    ∀ x i a, L x (i, a) = ∑ b, M a b * x (i, b)}
  mul_mem' := by
    rintro L L' ⟨M, h, k, e⟩ ⟨M', h', k', e'⟩
    refine ⟨M * M', ?_, ?_, fun x i a => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, h, Matrix.one_mul, h']
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M', k', Matrix.one_mul, k]
    · have e₂ : (fun b => L' x (i, b)) = M' *ᵥ fun b => x (i, b) := funext fun b => e' x i b
      change L (L' x) (i, a) = ((M * M') *ᵥ fun b => x (i, b)) a
      rw [← Matrix.mulVec_mulVec, ← e₂]
      exact e (L' x) i a
  one_mem' := ⟨1, by rw [Matrix.transpose_one, Matrix.one_mul],
    by rw [Matrix.transpose_one, Matrix.one_mul], fun x i a =>
    (congrFun (Matrix.one_mulVec fun b => x (i, b)) a).symm⟩
  inv_mem' := by
    rintro L ⟨M, h, k, e⟩
    refine ⟨Mᵀ, by rw [Matrix.transpose_transpose, k], by rw [Matrix.transpose_transpose, h], fun x i a => ?_⟩
    have hx : L (L⁻¹ x) = x := L.apply_symm_apply x
    have e' : (fun b => x (i, b)) = M *ᵥ fun b => (L⁻¹ x) (i, b) :=
      funext fun b => (congrFun hx (i, b)).symm.trans (e (L⁻¹ x) i b)
    change _ = (Mᵀ *ᵥ fun b => x (i, b)) a
    rw [e', Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The action of one orthogonal matrix. -/
def rotation {M : Matrix (Fin d) (Fin d) ℝ} (h : Mᵀ * M = 1) :
    (Fin k × Fin d → ℝ) ≃ₗ[ℝ] (Fin k × Fin d → ℝ) where
  toFun x z := (M *ᵥ fun b => x (z.1, b)) z.2
  map_add' x y := by
    funext z
    have : (fun b => (x + y) (z.1, b)) = (fun b => x (z.1, b)) + fun b => y (z.1, b) := rfl
    rw [this, Matrix.mulVec_add]
    rfl
  map_smul' c x := by
    funext z
    have : (fun b => (c • x) (z.1, b)) = c • fun b => x (z.1, b) := rfl
    rw [this, Matrix.mulVec_smul]
    rfl
  invFun x z := (Mᵀ *ᵥ fun b => x (z.1, b)) z.2
  left_inv x := by
    funext z
    change (Mᵀ *ᵥ (M *ᵥ fun b => x (z.1, b))) z.2 = _
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv x := by
    funext z
    change (M *ᵥ (Mᵀ *ᵥ fun b => x (z.1, b))) z.2 = _
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp h, Matrix.one_mulVec]

theorem rotation_mem {M : Matrix (Fin d) (Fin d) ℝ} (h : Mᵀ * M = 1) :
    rotation (k := k) h ∈ rotations k d := ⟨M, h, mul_eq_one_comm.mp h, fun _ _ _ => rfl⟩

theorem dot (u w : EuclideanSpace ℝ (Fin d)) : inner ℝ u w = ∑ a, u.ofLp a * w.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change w.ofLp a * u.ofLp a = _
  ring

/-- Equal scalar products give an orthogonal matrix. -/
theorem exists_rotation (x y : Fin k × Fin d → ℝ)
    (h : ∀ i j, ∑ a, x (i, a) * x (j, a) = ∑ a, y (i, a) * y (j, a)) :
    ∃ g ∈ rotations k d, g x = y := by
  let E := EuclideanSpace ℝ (Fin d)
  let v (x : Fin k × Fin d → ℝ) (i : Fin k) : E := WithLp.toLp 2 fun a => x (i, a)
  have gram (x : Fin k × Fin d → ℝ) (i j) : inner ℝ (v x i) (v x j) = ∑ a, x (i, a) * x (j, a) := dot _ _
  let A (x : Fin k × Fin d → ℝ) : (Fin k → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (v x)
  have eA (x c) : A x c = ∑ i, c i • v x i := rfl
  have nrm (c : Fin k → ℝ) : ‖A x c‖ = ‖A y c‖ := by
    have sq (x) : ‖A x c‖^2 = ∑ i, ∑ j, c i * (c j * ∑ a, x (i, a) * x (j, a)) := by
      rw [← real_inner_self_eq_norm_sq, eA, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, gram]
    have : ‖A x c‖^2 = ‖A y c‖^2 := by simp only [sq, h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have ker : LinearMap.ker (A x) ≤ LinearMap.ker (A y) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, ← nrm, hc, norm_zero]
  let L : LinearMap.range (A x) →ₗ[ℝ] E :=
    ((LinearMap.ker (A x)).liftQ (A y) ker) ∘ₗ (LinearMap.quotKerEquivRange (A x)).symm.toLinearMap
  have hL (c : Fin k → ℝ) (hc : A x c ∈ LinearMap.range (A x)) : L ⟨A x c, hc⟩ = A y c := by
    have : (LinearMap.quotKerEquivRange (A x)).symm ⟨A x c, hc⟩ = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      ext1
      exact (LinearMap.quotKerEquivRange_apply_mk (A x) c).symm
    change (LinearMap.ker (A x)).liftQ (A y) ker ((LinearMap.quotKerEquivRange (A x)).symm _) = _
    rw [this]
    exact Submodule.liftQ_apply _ _ _
  let I : LinearMap.range (A x) →ₗᵢ[ℝ] E := ⟨L, by
    rintro ⟨_, c, rfl⟩
    exact (congrArg _ (hL c _)).trans (nrm c).symm⟩
  let g : E →ₗᵢ[ℝ] E := I.extend
  have hg (i : Fin k) : g (v x i) = v y i := by
    have s (x) : A x (Pi.single i 1) = v x i := by
      rw [eA, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have := LinearIsometry.extend_apply I ⟨A x (Pi.single i 1), LinearMap.mem_range_self _ _⟩
    change g (A x (Pi.single i 1)) = L _ at this
    rwa [hL, s, s] at this
  let M : Matrix (Fin d) (Fin d) ℝ := fun a b => (g (EuclideanSpace.single b 1)).ofLp a
  have hM : Mᵀ * M = 1 := by
    ext b c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := g.inner_map_map (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)
    rw [dot, dot] at this
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp [eq_comm]
  refine ⟨rotation hM, rotation_mem hM, ?_⟩
  funext z
  change ∑ b, M z.2 b * x (z.1, b) = y z
  have e : v x z.1 = ∑ b, x (z.1, b) • EuclideanSpace.single b (1:ℝ) := by
    ext a
    simp [v, Pi.single_apply]
  have := congrArg (fun w : E => w.ofLp z.2) (hg z.1)
  simp only [e, map_sum, map_smul] at this
  have out (F : Fin d → E) : (∑ b, F b).ofLp z.2 = ∑ b, (F b).ofLp z.2 :=
    map_sum ({ toFun := fun w => w.ofLp z.2, map_zero' := rfl, map_add' := fun _ _ => rfl } : E →+ ℝ) F _
  rw [out] at this
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (this.trans rfl)
  exact mul_comm _ _

/-- The scalar product of the vectors i and j. -/
def scalar (i j : Fin k) : MvPolynomial (Fin k × Fin d) ℝ :=
  ∑ a, MvPolynomial.X (i, a) * MvPolynomial.X (j, a)

theorem scalar_eval (i j : Fin k) (x : Fin k × Fin d → ℝ) :
    MvPolynomial.eval x (scalar i j) = ∑ a, x (i, a) * x (j, a) := by simp [scalar]

theorem scalar_degree (i j : Fin k) : (scalar (d := d) i j).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem scalar_invariant (i j : Fin k) : isInvariant (rotations k d) (scalar i j) := by
  rintro g ⟨M, h, _, e⟩ x
  rw [scalar_eval, scalar_eval]
  simp only [e, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ b, ∑ a, ∑ c, M a b * x (i, b) * (M a c * x (j, c)) = x (i, b) * x (j, b) := by
    intro b
    rw [Finset.sum_comm]
    have (c : Fin d) : ∑ a, M a b * x (i, b) * (M a c * x (j, c)) =
        if b = c then x (i, b) * x (j, c) else 0 := by
      have := congrFun (congrFun h b) c
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [Matrix.transpose_apply] at this
      calc _ = (∑ a, M a b * M a c) * (x (i, b) * x (j, c)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = _ := by rw [this]; split_ifs <;> simp
    simp [this]
  simp [this]

/-- An even polynomial of degree at most n is one of degree at most n/2 in the square. -/
theorem even_poly {p : Polynomial ℝ} (h : ∀ s, p.eval (-s) = p.eval s) {n : ℕ}
    (hn : p.natDegree ≤ n) : ∃ q : Polynomial ℝ, q.natDegree ≤ n/2 ∧ ∀ s, p.eval s = q.eval (s^2) := by
  have h1 : p.comp (Polynomial.C (-1) * Polynomial.X) = p := Polynomial.funext fun s => by simp [h]
  have odd (i : ℕ) (hi : ¬ 2 ∣ i) : p.coeff i = 0 := by
    have := congrArg (fun p : Polynomial ℝ => p.coeff i) h1
    simp only [Polynomial.comp_C_mul_X_coeff] at this
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at this
    linarith
  have e : Polynomial.expand ℝ 2 (Polynomial.contract 2 p) = p := by
    ext i
    rw [Polynomial.coeff_expand two_pos]
    split_ifs with hi
    · rw [Polynomial.coeff_contract two_ne_zero, Nat.div_mul_cancel hi]
    · exact (odd i hi).symm
  refine ⟨Polynomial.contract 2 p, ?_, fun s => ?_⟩
  · rw [Nat.le_div_iff_mul_le two_pos, ← Polynomial.natDegree_expand, e]
    exact hn
  · conv_lhs => rw [← e]
    rw [Polynomial.expand_eval]

/-- The values of a polynomial on a line through the origin. -/
theorem exists_ray {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ P.totalDegree ∧
      ∀ s : ℝ, p.eval s = MvPolynomial.eval (s • x) P := by
  refine ⟨∑ m ∈ P.support, Polynomial.C (P.coeff m * ∏ i, x i ^ m i) * Polynomial.X ^ (∑ i, m i),
    ?_, fun s => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.eval_eq', Pi.smul_apply, smul_eq_mul,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

theorem vector_sizes (hk : 0 < k) (hd : 0 < d) {Ω : Set (Fin k × Fin d → ℝ)} (cpt : IsCompact Ω)
    (hΩ : (interior Ω).Nonempty) (h : ℕ) (hh : 0 < h) (n : ℕ) :
    (LostPrinciple.tellsBounded (shown (rotations k d) Ω) h n ↔ 2 * (2*h-1) ≤ n) ∧
    (LostPrinciple.tellsAny (shown (rotations k d) Ω) h n ↔ 2*2*h ≤ n) := by
  have := orbits_compact (rotations k d) Ω cpt
  have sep : LostPrinciple.separates (shown (rotations k d) Ω) 2 := by
    intro x y ne
    obtain ⟨x, rfl⟩ := orbitOf_surjective _ Ω x
    obtain ⟨y, rfl⟩ := orbitOf_surjective _ Ω y
    by_contra! H
    refine ne (Quotient.sound (exists_rotation x.1 y.1 fun i j => ?_))
    have := H _ (onOrbits_shown _ Ω _ (scalar_invariant i j) (scalar_degree i j))
    simpa [scalar_eval] using this
  have := singletons sep
  -- an interior point different from the origin
  obtain ⟨v, hv, v0⟩ : ∃ v ∈ interior Ω, v ≠ 0 := by
    obtain ⟨w, hw⟩ := hΩ
    by_contra! H
    have w0 := H w hw
    obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have : (fun _ => ε/2 : Fin k × Fin d → ℝ) ∈ Metric.ball w ε := by
      rw [w0, Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      simp only [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have := congrFun (H _ (ball this)) (⟨0, hk⟩, ⟨0, hd⟩)
    simp only [Pi.zero_apply] at this
    linarith
  let S : MvPolynomial (Fin k × Fin d) ℝ := ∑ i, scalar i i
  have iS : isInvariant (rotations k d) S := by
    intro g hg x
    simp only [S, map_sum]
    exact Finset.sum_congr rfl fun i _ => scalar_invariant i i g hg x
  have dS : S.totalDegree ≤ 2 := MvPolynomial.totalDegree_finsetSum_le fun i _ => scalar_degree i i
  have eS (x) : MvPolynomial.eval x S = ∑ i, ∑ a, x (i, a) * x (i, a) := by
    simp only [S, map_sum, scalar_eval]
  let c := MvPolynomial.eval v S
  have hc : c ≠ 0 := by
    intro h0
    apply v0
    funext z
    rw [show c = _ from eS v] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun a _ => mul_self_nonneg _).mp h0 z.1 (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).mp h1 z.2
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp h2
  have cs (s : ℝ) : MvPolynomial.eval (s • v) S = s^2 * c := by
    rw [show c = _ from eS v, eS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  -- points on the ray through v
  have cont : Filter.Tendsto (fun j : ℕ => (1 + 1/((j:ℝ)+1)) • v) Filter.atTop (nhds v) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const v
    simpa using this
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (cont.eventually (mem_interior_iff_mem_nhds.mp hv))
  let s (j : ℕ) : ℝ := 1 + 1/(((j₀ + j : ℕ):ℝ)+1)
  let a (j : ℕ) : Orbits (rotations k d) Ω :=
    orbitOf _ Ω ⟨s j • v, hj₀ (j₀ + j) (Nat.le_add_right _ _)⟩
  let f := onOrbits (rotations k d) Ω S iS
  have fa (j : ℕ) : f (a j) = s j ^ 2 * c := cs (s j)
  have spos (j : ℕ) : 0 < s j := by positivity
  have inja : Function.Injective a := by
    intro i j h
    have := congrArg f h
    rw [fa, fa] at this
    have := (sq_eq_sq₀ (spos i).le (spos j).le).mp (mul_right_cancel₀ hc this)
    simp only [s, add_right_inj, one_div, inv_inj, add_left_inj, Nat.cast_inj] at this
    omega
  have line (N : ℕ) : ∃ Z : Finset (Orbits (rotations k d) Ω), Z.card = N ∧
      LostPrinciple.inLine (shown (rotations k d) Ω) 2 Z := by
    refine ⟨(range N).image a, by rw [Finset.card_image_of_injective _ inja, card_range], f,
      onOrbits_shown _ Ω S iS dS, fun n g hg => ?_⟩
    obtain ⟨P, dP, iP, eP⟩ := hg
    obtain ⟨p, dp, ep⟩ := exists_ray P v
    obtain ⟨q, dq, eq⟩ := even_poly (fun t => by
      have h1 : (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * (-1) = 1 := by simp
      have h2 := iP (rotation h1) (rotation_mem h1) (t • v)
      rw [ep, ep, ← h2]
      congr 2
      funext z
      change _ = ((-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ fun b => (t • v) (z.1, b)) z.2
      simp [Matrix.neg_mulVec]) (dp.trans dP)
    refine ⟨q.comp (Polynomial.C c⁻¹ * Polynomial.X), ?_, ?_⟩
    · rw [Polynomial.natDegree_comp]
      refine le_trans (Nat.mul_le_mul_left _ (?_ : _ ≤ 1)) (by simpa using dq)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [Polynomial.eval_comp, fa]
      have : g (a j) = p.eval (s j) := (eP _).trans (ep (s j)).symm
      rw [this, eq]
      congr 1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp
  exact ⟨(LostPrinciple.bounded_sharp (shown_report _ _) two_pos sep hh).mpr (line _) n,
    LostPrinciple.any_sharp (shown_report _ _) two_pos sep hh (line _) n⟩

end LostOrbits
