module

public import Review.LostTypicalProof.PartFour
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Polynomials with a positive definite second derivative, and prescribed values and derivatives
-/

noncomputable section
open Finset
open scoped Classical Topology Matrix
namespace FiniteMath.LostRandom

variable {r : ℕ}

abbrev Poly (r : ℕ) := MvPolynomial (Fin r) ℝ

theorem cont (Q : Poly r) : Continuous fun z : Fin r → ℝ => MvPolynomial.eval z Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

/-- The second derivative of F at z in direction v. -/
def bend (F : Poly r) (z v : Fin r → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * MvPolynomial.eval z (MvPolynomial.pderiv j (MvPolynomial.pderiv i F))

theorem line_deriv (Q : Poly r) (y v : Fin r → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (y + t • v) Q)
      (∑ i, v i * MvPolynomial.eval (y + t • v) (MvPolynomial.pderiv i Q)) t := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℝ => (y + t • v) j) (v j) t := by
      simpa using ((hasDerivAt_id' t).mul_const (v j)).const_add (y j)
    have := hp.fun_mul hj
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    convert this using 1
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_X_self, map_one]; ring
      · intro i _ ne
        rw [MvPolynomial.pderiv_X_of_ne ne.symm]; simp
      · simp

theorem line_bend (F : Poly r) (y v : Fin r → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, v i * MvPolynomial.eval (y + t • v) (MvPolynomial.pderiv i F))
      (bend F (y + t • v) v) t := by
  have : bend F (y + t • v) v = ∑ i, v i * ∑ j, v j * MvPolynomial.eval (y + t • v)
      (MvPolynomial.pderiv j (MvPolynomial.pderiv i F)) := by
    simp only [bend, Finset.mul_sum, mul_assoc]
  rw [this]
  exact HasDerivAt.fun_sum fun i _ => (line_deriv _ y v t).const_mul (v i)

/-- On a convex set with positive definite second derivative a zero with zero derivative is the
only zero, and the other values are positive. -/
theorem bowl {W : Set (Fin r → ℝ)} (hW : Convex ℝ W) {F : Poly r}
    (H : ∀ z ∈ W, ∀ v, v ≠ 0 → 0 < bend F z v) {y : Fin r → ℝ} (hy : y ∈ W)
    (h0 : MvPolynomial.eval y F = 0) (h1 : ∀ i, MvPolynomial.eval y (MvPolynomial.pderiv i F) = 0)
    {z : Fin r → ℝ} (hz : z ∈ W) (ne : z ≠ y) : 0 < MvPolynomial.eval z F := by
  let v := z - y
  have v0 : v ≠ 0 := sub_ne_zero.mpr ne
  have on (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : y + t • v ∈ W := hW.add_smul_sub_mem hy hz ht
  let φ (t : ℝ) := MvPolynomial.eval (y + t • v) F
  let ψ (t : ℝ) := ∑ i, v i * MvPolynomial.eval (y + t • v) (MvPolynomial.pderiv i F)
  have d1 (t : ℝ) : HasDerivAt φ (ψ t) t := line_deriv F y v t
  have d2 (t : ℝ) : HasDerivAt ψ (bend F (y + t • v) v) t := line_bend F y v t
  have inc : StrictMonoOn ψ (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t _ => (d2 t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(d2 t).deriv]
    exact H _ (on t (interior_subset ht)) v v0
  have ψ0 : ψ 0 = 0 := by simp [ψ, h1]
  have inc' : StrictMonoOn φ (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t _ => (d1 t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(d1 t).deriv, ← ψ0]
    rw [interior_Icc] at ht
    exact inc ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have := inc' ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have e0 : φ 0 = 0 := by simp [φ, h0]
  have e1 : φ 1 = MvPolynomial.eval z F := by simp [φ, v]
  rwa [e0, e1] at this

section family
variable {κ : Type*} [Fintype κ]

/-- The linear combination of the polynomials P i with coefficients c i. -/
def comb (P : κ → Poly r) (c : κ → ℝ) : Poly r := ∑ i, c i • P i

theorem comb_eval (P : κ → Poly r) (c : κ → ℝ) (z : Fin r → ℝ) :
    MvPolynomial.eval z (comb P c) = ∑ i, c i * MvPolynomial.eval z (P i) := by
  rw [comb, map_sum]
  exact Finset.sum_congr rfl fun i _ => MvPolynomial.smul_eval _ _ _

theorem comb_deriv (P : κ → Poly r) (c : κ → ℝ) (i : Fin r) :
    MvPolynomial.pderiv i (comb P c) = comb (fun k => MvPolynomial.pderiv i (P k)) c := by
  rw [comb, map_sum]
  exact Finset.sum_congr rfl fun k _ => Derivation.map_smul _ _ _

theorem comb_cont (P : κ → Poly r) :
    Continuous fun p : (κ → ℝ) × (Fin r → ℝ) => MvPolynomial.eval p.2 (comb P p.1) := by
  simp only [comb_eval]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((cont (P i)).comp continuous_snd)

theorem bend_cont (P : κ → Poly r) :
    Continuous fun p : ((κ → ℝ) × (Fin r → ℝ)) × (Fin r → ℝ) => bend (comb P p.1.1) p.1.2 p.2 := by
  simp only [bend, comb_deriv]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul (by fun_prop) ?_
  exact (comb_cont _).comp continuous_fst

theorem bend_smul (F : Poly r) (z v : Fin r → ℝ) (s : ℝ) : bend F z (s • v) = s^2 * bend F z v := by
  simp only [bend, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bend_near (P : κ → Poly r) {c₀ : κ → ℝ} {x : Fin r → ℝ}
    (H : ∀ v, v ≠ 0 → 0 < bend (comb P c₀) x v) :
    ∀ᶠ p : (κ → ℝ) × (Fin r → ℝ) in 𝓝 (c₀, x), ∀ v, v ≠ 0 → 0 < bend (comb P p.1) p.2 v := by
  have := (isCompact_sphere (0 : Fin r → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := (c₀, x)) (P := fun p v => 0 < bend (comb P p.1) p.2 v) fun v hv => by
      have v0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      exact (bend_cont P).continuousAt.eventually (lt_mem_nhds (H v v0))
  filter_upwards [this] with p hp v v0
  have n0 : 0 < ‖v‖ := norm_pos_iff.mpr v0
  have := hp (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
  rw [bend_smul] at this
  exact pos_of_mul_pos_right this (by positivity)

/-- Near a point with positive definite second derivative, and for nearby coefficients. -/
theorem bowl_near (P : κ → Poly r) {c₀ : κ → ℝ} {x : Fin r → ℝ}
    (H : ∀ v, v ≠ 0 → 0 < bend (comb P c₀) x v) :
    ∃ ε > 0, ∀ δ ≤ ε, ∀ᶠ c in 𝓝 c₀, (∀ z ∈ Metric.ball x δ, ∀ v, v ≠ 0 → 0 < bend (comb P c) z v) ∧
      ∀ y ∈ Metric.ball x δ, MvPolynomial.eval y (comb P c) = 0 →
      (∀ i, MvPolynomial.eval y (MvPolynomial.pderiv i (comb P c)) = 0) →
      ∀ z ∈ Metric.ball x δ, z ≠ y → 0 < MvPolynomial.eval z (comb P c) := by
  have := bend_near P H
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, h⟩ := Filter.eventually_prod_iff.mp this
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.mp hB
  refine ⟨ε, ε0, fun δ hδ => ?_⟩
  filter_upwards [hA] with c hc
  have k : ∀ z ∈ Metric.ball x δ, ∀ v, v ≠ 0 → 0 < bend (comb P c) z v :=
    fun z hz => h hc (hε z (Metric.ball_subset_ball hδ hz))
  exact ⟨k, fun y hy h0 h1 z hz ne => bowl (convex_ball x δ) k hy h0 h1 hz ne⟩

theorem away (P : κ → Poly r) {c₀ : κ → ℝ} {K : Set (Fin r → ℝ)} (hK : IsCompact K)
    (H : ∀ z ∈ K, 0 < MvPolynomial.eval z (comb P c₀)) :
    ∀ᶠ c in 𝓝 c₀, ∀ z ∈ K, 0 < MvPolynomial.eval z (comb P c) :=
  hK.eventually_forall_of_forall_eventually fun z hz =>
    (comb_cont P).continuousAt.eventually (lt_mem_nhds (H z hz))

end family

section jets
variable {J : Type*} [Fintype J]

/-- Values and first derivatives of Q at the points y j. -/
def tip (y : J → Fin r → ℝ) (Q : Poly r) : J × Option (Fin r) → ℝ :=
  fun x => MvPolynomial.eval (y x.1) (x.2.elim Q fun i => MvPolynomial.pderiv i Q)

theorem tip_comb {κ : Type*} [Fintype κ] (y : J → Fin r → ℝ) (P : κ → Poly r) (c : κ → ℝ) :
    tip y (comb P c) = ∑ k, c k • tip y (P k) := by
  funext ⟨j, o⟩
  rw [Finset.sum_apply]
  cases o with
  | none => exact comb_eval P c (y j)
  | some i => simp only [tip, Option.elim, comb_deriv, comb_eval]; rfl

theorem tip_cont (Q : Poly r) : Continuous fun y : J → Fin r → ℝ => tip y Q :=
  continuous_pi fun x => (cont _).comp (continuous_apply x.1)

/-- Independent values and derivatives stay independent near x, with a continuous choice. -/
theorem correct (A : Submodule ℝ (Poly r)) {x : J → Fin r → ℝ}
    (ind : ∀ a, ∃ Q ∈ A, tip x Q = a) :
    ∃ b : J × Option (Fin r) → Poly r, (∀ k, b k ∈ A) ∧
      ∃ N : (J → Fin r → ℝ) → Matrix (J × Option (Fin r)) (J × Option (Fin r)) ℝ,
        ContinuousAt N x ∧ ∀ᶠ y in 𝓝 x, ∀ a, tip y (comb b (N y *ᵥ a)) = a := by
  choose b hb eb using fun k : J × Option (Fin r) => ind (Pi.single k 1)
  let M (y : J → Fin r → ℝ) : Matrix (J × Option (Fin r)) (J × Option (Fin r)) ℝ :=
    fun i k => tip y (b k) i
  have cM : Continuous M := continuous_matrix fun i k => (continuous_apply i).comp (tip_cont (b k))
  have M1 : M x = 1 := by
    ext i k
    simp only [M, eb, Matrix.one_apply, Pi.single_apply]
  refine ⟨b, hb, fun y => (M y)⁻¹, ?_, ?_⟩
  · refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) cM.continuousAt
    rw [M1, Matrix.det_one]
    simpa only [Units.val_one] using NormedRing.inverse_continuousAt (1 : ℝˣ)
  · have cd : Continuous fun y => (M y).det := cM.matrix_det
    have : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 :=
      cd.continuousAt.eventually_ne (by rw [M1, Matrix.det_one]; exact one_ne_zero)
    filter_upwards [this] with y hy a
    have e : tip y (comb b ((M y)⁻¹ *ᵥ a)) = M y *ᵥ ((M y)⁻¹ *ᵥ a) := by
      rw [tip_comb]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, M]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy),
      Matrix.one_mulVec]

end jets

end FiniteMath.LostRandom
