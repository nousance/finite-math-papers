module

public import Review.LostFoldProof.System
public import Review.LostNearProof.Near
public import Review.LostTypicalProof.Nearby

@[expose] public section

/-!
# A folding map for a finite linear group
-/

noncomputable section
open Finset LostOrbits
open scoped Classical Topology Matrix
namespace FiniteMath.LostFold

variable {r k : ℕ}

/-- The matrix of first derivatives of the polynomials F i. -/
def jacobian (F : Fin r → MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ) : Mat r :=
  fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (F i))

/-- Where the first derivatives are independent, all values near F x occur near x. -/
theorem open_at (F : Fin r → MvPolynomial (Fin r) ℝ) {x : Fin r → ℝ} (h : (jacobian F x).det ≠ 0)
    {V : Set (Fin r → ℝ)} (hV : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (fun i => MvPolynomial.eval x (F i)), ∃ z ∈ V, ∀ i, MvPolynomial.eval z (F i) = y i := by
  let Φ : (Fin r → ℝ) → (Fin r → ℝ) := fun x i => MvPolynomial.eval x (F i)
  have hF : ContDiff ℝ 1 Φ := contDiff_pi.mpr fun i => LostOrbits.eval_contDiff _
  have st : HasStrictFDerivAt Φ (fderiv ℝ Φ x) x := hF.contDiffAt.hasStrictFDerivAt
    (hF.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
  have injD : Function.Injective (fderiv ℝ Φ x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    by_contra v0
    refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, v0, funext fun i => ?_⟩)
    have line : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
      rw [one_smul] at this
      exact this
    have hd : HasFDerivAt Φ (fderiv ℝ Φ x) (x + (0:ℝ) • v) := by simpa using st.hasFDerivAt
    have h1 := hasDerivAt_pi.mp (hd.comp_hasDerivAt (0:ℝ) line) i
    rw [hv] at h1
    have h2 := h1.unique (LostRandom.line_deriv (F i) x v 0)
    simp only [Pi.zero_apply, zero_smul, add_zero] at h2
    rw [Pi.zero_apply, h2]
    change ∑ j, jacobian F x i j * v j = _
    exact Finset.sum_congr rfl fun j _ => mul_comm (jacobian F x i j) (v j)
  have surj : (fderiv ℝ Φ x).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp injD)
  have := Filter.image_mem_map (m := Φ) hV
  rw [st.map_nhds_eq_of_surj surj] at this
  filter_upwards [this] with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz, fun i => rfl⟩

variable (c : Fin r → Fin k → Fin r → ℝ)

theorem lists_jacobian {σ : Fin r → Fin k} {x : Fin r → ℝ} (hx : ∀ i, c i (σ i) ⬝ᵥ x = 1)
    (other : ∀ i j, j ≠ σ i → c i j ⬝ᵥ x ≠ 1) (h : (Matrix.det fun i => c i (σ i)) ≠ 0) :
    (jacobian (fun i => (lists c i).prod) x).det ≠ 0 := by
  let o (i : Fin r) : ℝ := ∏ j ∈ univ.erase (σ i), (c i j ⬝ᵥ x - 1)
  have o0 (i) : o i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (other i j (Finset.ne_of_mem_erase hj))
  have e : jacobian (fun i => (lists c i).prod) x =
      Matrix.diagonal o * (Matrix.of fun i => c i (σ i)) := by
    ext i b
    rw [Matrix.diagonal_mul, jacobian, lists, List.prod_ofFn,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ i)), MvPolynomial.pderiv_mul, map_add, map_mul,
      map_mul, aff_eval, hx, sub_self, zero_mul, add_zero, map_prod]
    simp only [aff_eval, o]
    rw [mul_comm]
    congr 1
    simp [aff, MvPolynomial.pderiv_X, Pi.single_apply]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => o0 i) h

variable {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}

/-- The folding map: r invariant products of k = |G| affine forms such that near 0 every system
has k^r different real solutions, interior points of Ω with trivial stabilizer. -/
theorem fold [Finite G] (h0 : (0 : Fin r → ℝ) ∈ interior Ω) :
    ∃ c : Fin r → Fin (Nat.card G) → Fin r → ℝ,
      (∀ σ : Fin r → Fin (Nat.card G), (Matrix.det fun i => c i (σ i)) ≠ 0) ∧
      (∀ i, isInvariant G (lists c i).prod) ∧
      ∃ U : Set (Fin r → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
        ∃ x : (Fin r → Fin (Nat.card G)) → Fin r → ℝ, Function.Injective x ∧
          (∀ σ i, MvPolynomial.eval (x σ) (lists c i).prod = y i) ∧
          (∀ σ, x σ ∈ interior Ω) ∧ (∀ σ, ∀ g ∈ G, g (x σ) = x σ → g = 1) ∧
          ∀ σ, (jacobian (fun i => (lists c i).prod) (x σ)).det ≠ 0 := by
  let k := Nat.card G
  let e : Fin k ≃ G := (Finite.equivFin G).symm
  let N (j : Fin k) : Mat r := LinearMap.toMatrix' (e j).1.toLinearMap
  have hN (j) (x : Fin r → ℝ) : N j *ᵥ x = (e j).1 x := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have injN : Function.Injective N := fun i j h => e.injective (Subtype.ext (LinearEquiv.ext fun x => by
    rw [← hN, ← hN, h]))
  have invN (j) : IsUnit (N j).det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [hN] at hv
    exact v0 ((e j).1.map_eq_zero_iff.mp hv)
  obtain ⟨l, dl, sl⟩ := general_forms N injN invN
  -- the unscaled solutions
  let u (σ : Fin r → Fin k) : Fin r → ℝ := (turn N l σ)⁻¹ *ᵥ 1
  have hu (σ) : turn N l σ *ᵥ u σ = 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (dl σ)), Matrix.one_mulVec]
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ σ, s • u σ ∈ interior Ω := by
    have : ∀ᶠ s in 𝓝 (0:ℝ), ∀ σ, s • u σ ∈ interior Ω := Filter.eventually_all.mpr fun σ => by
      have c : Continuous fun s : ℝ => s • u σ := by fun_prop
      have := c.tendsto 0
      rw [zero_smul] at this
      exact this.eventually (isOpen_interior.mem_nhds h0)
    obtain ⟨s, h1, h2⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
    exact ⟨s, h2, h1⟩
  let c (i : Fin r) (j : Fin k) : Fin r → ℝ := s⁻¹ • (l i ᵥ* N j)
  let w (σ : Fin r → Fin k) := s • u σ
  have cw (i j) (x : Fin r → ℝ) : c i j ⬝ᵥ (s • x) = (l i ᵥ* N j) ⬝ᵥ x := by
    simp only [c, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ s0.ne', one_mul]
  have cg (i j) (x : Fin r → ℝ) : c i j ⬝ᵥ x = s⁻¹ * (l i ⬝ᵥ (e j).1 x) := by
    simp only [c, smul_dotProduct, smul_eq_mul]
    rw [← Matrix.dotProduct_mulVec, hN]
  have on (σ i) : c i (σ i) ⬝ᵥ w σ = 1 := by
    rw [cw]; exact congrFun (hu σ) i
  have dc (σ : Fin r → Fin k) : (Matrix.det fun i => c i (σ i)) ≠ 0 := by
    have : (fun i => c i (σ i)) = s⁻¹ • turn N l σ := rfl
    change Matrix.det (fun i => c i (σ i)) ≠ 0
    rw [this, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero s0.ne')) (dl σ)
  have only (σ τ : Fin r → Fin k) (h : ∀ i, c i (τ i) ⬝ᵥ w σ = 1) : τ = σ := by
    by_contra ne
    refine sl σ τ (Ne.symm ne) (u σ) (hu σ) (funext fun i => ?_)
    have := h i
    rw [cw] at this
    exact this
  have other (σ i j) (hj : j ≠ σ i) : c i j ⬝ᵥ w σ ≠ 1 := fun h => hj (by
    have := only σ (Function.update σ i j) fun i' => by
      by_cases k : i' = i
      · subst k; simpa using h
      · rw [Function.update_of_ne k]; exact on σ i'
    simpa using congrFun this i)
  have injw : Function.Injective w := fun σ τ h => only τ σ fun i => by rw [← h]; exact on σ i
  have free (σ) (g) (hg : g ∈ G) (fix : g (w σ) = w σ) : g = 1 := by
    rcases isEmpty_or_nonempty (Fin r) with he | ⟨⟨i⟩⟩
    · exact LinearEquiv.ext fun x => Subsingleton.elim _ _
    · have := only σ (fun i => e.symm (e (σ i) * ⟨g, hg⟩)) fun i => by
        rw [cg, Equiv.apply_symm_apply]
        change s⁻¹ * (l i ⬝ᵥ (e (σ i)).1 (g (w σ))) = 1
        rw [fix, ← cg, on]
      have := congrFun this i
      rw [Equiv.symm_apply_eq] at this
      exact congrArg Subtype.val (mul_eq_left.mp this)
  have inv (i) : isInvariant G (lists c i).prod := fun g hg x => by
    rw [lists_prod, lists_prod]
    refine Fintype.prod_equiv ⟨fun j => e.symm (e j * ⟨g, hg⟩), fun j => e.symm (e j * ⟨g, hg⟩⁻¹),
      fun j => by simp, fun j => by simp⟩ _ _ fun j => ?_
    simp only [Equiv.coe_fn_mk]
    rw [cg, cg, Equiv.apply_symm_apply]
    rfl
  let F (i : Fin r) := (lists c i).prod
  have van (σ) : (fun i => MvPolynomial.eval (w σ) (F i)) = 0 := funext fun i => by
    rw [lists_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (σ i)) (by rw [on, sub_self])
  have jac (σ) : (jacobian F (w σ)).det ≠ 0 := lists_jacobian c (on σ) (other σ) (dc σ)
  obtain ⟨O, hO, dis⟩ := (Set.finite_range w).t2_separation
  let V (σ) : Set (Fin r → ℝ) := {x | x ∈ O (w σ) ∧ x ∈ interior Ω ∧ (∀ g : G, g ≠ 1 → g.1 x ≠ x) ∧
    (jacobian F x).det ≠ 0}
  have hV (σ) : V σ ∈ 𝓝 (w σ) := by
    have h1 := (hO (w σ)).2.mem_nhds (hO (w σ)).1
    have h2 := isOpen_interior.mem_nhds (hs σ)
    have h3 : ∀ᶠ x in 𝓝 (w σ), ∀ g : G, g ≠ 1 → g.1 x ≠ x := Filter.eventually_all.mpr fun g => by
      by_cases g1 : g = 1
      · exact Filter.Eventually.of_forall fun _ h => absurd g1 h
      · have cont : Continuous g.1 := g.1.toLinearMap.continuous_of_finiteDimensional
        have ne : g.1 (w σ) ≠ w σ := fun h => g1 (Subtype.ext (free σ g.1 g.2 h))
        exact Filter.mem_of_superset ((isOpen_ne_fun cont continuous_id).mem_nhds ne) fun _ h _ => h
    have h4 : ∀ᶠ x in 𝓝 (w σ), (jacobian F x).det ≠ 0 := by
      have : Continuous fun x => (jacobian F x).det :=
        Continuous.matrix_det (continuous_matrix fun i j => LostRandom.cont _)
      exact this.continuousAt.eventually_ne (jac σ)
    filter_upwards [h1, h2, h3, h4] with x a b c d
    exact ⟨a, b, c, d⟩
  have near : ∀ᶠ y in 𝓝 (0 : Fin r → ℝ), ∀ σ, ∃ z ∈ V σ, ∀ i, MvPolynomial.eval z (F i) = y i :=
    Filter.eventually_all.mpr fun σ => by
      have := open_at F (jac σ) (hV σ)
      rwa [van σ] at this
  obtain ⟨U, hU, oU, U0⟩ := eventually_nhds_iff.mp near
  refine ⟨c, dc, inv, U, oU, ⟨0, U0⟩, fun y hy => ?_⟩
  choose x hx ex using hU y hy
  refine ⟨x, fun σ τ h => ?_, ex, fun σ => (hx σ).2.1, fun σ g hg h => ?_, fun σ => (hx σ).2.2.2⟩
  · by_contra ne
    have := dis ⟨σ, rfl⟩ ⟨τ, rfl⟩ (injw.ne ne)
    exact Set.disjoint_left.mp this (hx σ).1 (h ▸ (hx τ).1)
  · by_contra g1
    exact (hx σ).2.2.1 ⟨g, hg⟩ (fun k => g1 (congrArg Subtype.val k)) h

end FiniteMath.LostFold
