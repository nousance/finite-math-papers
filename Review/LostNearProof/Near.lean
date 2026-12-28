module

public import Review.LostNearProof.Local
public import Review.LostRandomProof.Targets

@[expose] public section

/-!
# Targets near a target with a good certificate
-/

noncomputable section
open MeasureTheory Finset LostOrbits
open scoped Classical Topology Matrix
namespace FiniteMath.LostRandom

variable {r h : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}

/-- Invariant polynomials of degree at most D. -/
def fixed (G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))) (D : ℕ) : Submodule ℝ (Poly r) where
  carrier := {Q | Q.totalDegree ≤ D ∧ isInvariant G Q}
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le a c),
    fun g hg x => by rw [map_add, map_add, b g hg, d g hg]⟩
  zero_mem' := ⟨by simp, fun g _ x => by simp⟩
  smul_mem' := fun c _ ⟨a, b⟩ => ⟨(MvPolynomial.totalDegree_smul_le _ _).trans a,
    fun g hg x => by rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, b g hg]⟩

/-- A nonnegative polynomial has zero derivative at an interior zero. -/
theorem inner_deriv {f : Poly r} (pos : ∀ z ∈ Ω, 0 ≤ MvPolynomial.eval z f) {x : Fin r → ℝ}
    (hx : x ∈ interior Ω) (h0 : MvPolynomial.eval x f = 0) (i : Fin r) :
    MvPolynomial.eval x (MvPolynomial.pderiv i f) = 0 := by
  have d := LostTypical.hasDerivAt_eval f x i (x i)
  rw [Function.update_eq_self] at d
  refine IsLocalMin.hasDerivAt_eq_zero ?_ d
  have c : Continuous fun s : ℝ => Function.update x i s := continuous_const.update i continuous_id
  have near := c.tendsto (x i)
  rw [Function.update_eq_self] at near
  filter_upwards [near.eventually (mem_interior_iff_mem_nhds.mp hx)] with s hs
  rw [Function.update_eq_self, h0]
  exact pos _ hs

theorem comb_mem {κ : Type*} [Fintype κ] (A : Submodule ℝ (Poly r)) {P : κ → Poly r}
    (hP : ∀ k, P k ∈ A) (c : κ → ℝ) : comb P c ∈ A :=
  A.sum_mem fun k _ => A.smul_mem _ (hP k)

theorem certificate [Finite G] (compact : IsCompact Ω) {D : ℕ} {f : Poly r} (hf : f ∈ fixed G D)
    (pos : ∀ z ∈ Ω, 0 ≤ MvPolynomial.eval z f) {x : Fin h → Fin r → ℝ}
    (zero : ∀ z ∈ Ω, MvPolynomial.eval z f = 0 ↔ ∃ j, ∃ g ∈ G, z = g (x j))
    (inner : ∀ j, x j ∈ interior Ω)
    (convex : ∀ j v, v ≠ 0 → 0 < bend f (x j) v)
    (ind : ∀ a, ∃ Q ∈ fixed G D, tip x Q = a) :
    ∀ᶠ y in 𝓝 x, (∃ F ∈ fixed G D, (∀ z ∈ Ω, 0 ≤ MvPolynomial.eval z F) ∧
      ∀ z ∈ Ω, MvPolynomial.eval z F = 0 ↔ ∃ j, ∃ g ∈ G, z = g (y j)) ∧
      ∀ a, ∃ Q ∈ fixed G D, tip y Q = a := by
  obtain ⟨b, hb, N, cN, hN⟩ := correct (fixed G D) ind
  let P : Option (Fin h × Option (Fin r)) → Poly r := fun o => o.elim f b
  have hP (o) : P o ∈ fixed G D := by cases o <;> simp [P, hf, hb]
  let c (y : Fin h → Fin r → ℝ) : Option (Fin h × Option (Fin r)) → ℝ :=
    fun o => o.elim 1 fun k => - (N y *ᵥ tip y f) k
  have tip0 : tip x f = 0 := by
    have z0 (j) : MvPolynomial.eval (x j) f = 0 :=
      (zero _ (interior_subset (inner j))).mpr ⟨j, 1, G.one_mem, rfl⟩
    funext ⟨j, o⟩
    cases o with
    | none => exact z0 j
    | some i => exact inner_deriv pos (inner j) (z0 j) i
  have cc : ContinuousAt c x := by
    refine continuousAt_pi.mpr fun o => ?_
    cases o with
    | none => exact continuousAt_const
    | some k =>
      refine ContinuousAt.neg ?_
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finsetSum _ fun l _ => ContinuousAt.mul ?_ ?_
      · exact ((continuous_apply l).comp (continuous_apply k)).continuousAt.comp cN
      · exact ((continuous_apply l).comp (tip_cont f)).continuousAt
  have split (y) : comb P (c y) = f - comb b (N y *ᵥ tip y f) := by
    simp only [comb, Fintype.sum_option, P, c, Option.elim, one_smul, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have c0 : comb P (c x) = f := by
    rw [split, tip0, Matrix.mulVec_zero]
    simp [comb]
  choose ε ε0 hε using fun j => bowl_near P (c₀ := c x) (x := x j) (by rw [c0]; exact convex j)
  let K : Set (Fin r → ℝ) := Ω \ ⋃ j, ⋃ g : G, g.1 '' Metric.ball (x j) (ε j)
  have hK : IsCompact K := compact.diff (isOpen_iUnion fun j => isOpen_iUnion fun g => by
    exact (g.1.toContinuousLinearEquiv.toHomeomorph.isOpenMap) _ Metric.isOpen_ball)
  have hK0 : ∀ z ∈ K, 0 < MvPolynomial.eval z (comb P (c x)) := by
    rintro z ⟨hz, nz⟩
    rw [c0]
    refine lt_of_le_of_ne (pos z hz) fun e => nz ?_
    obtain ⟨j, g, hg, rfl⟩ := (zero z hz).mp e.symm
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨g, hg⟩, x j, Metric.mem_ball_self (ε0 j), rfl⟩⟩
  have near : ∀ᶠ y in 𝓝 x, ∀ j, y j ∈ Metric.ball (x j) (ε j) :=
    Filter.eventually_all.mpr fun j =>
      (continuous_apply j).continuousAt.eventually (Metric.ball_mem_nhds _ (ε0 j))
  filter_upwards [hN, near, cc.eventually (away P hK hK0),
    cc.eventually (Filter.eventually_all.mpr fun j => hε j (ε j) le_rfl)] with y hN near far bow
  refine ⟨⟨comb P (c y), comb_mem _ hP _, ?_⟩, fun a => ⟨_, comb_mem _ hb _, hN a⟩⟩
  have inv := (comb_mem _ hP (c y)).2
  have t0 : tip y (comb P (c y)) = 0 := by
    have e : tip y (comb P (c y)) = tip y f - tip y (comb b (N y *ᵥ tip y f)) := by
      rw [split]
      funext ⟨j, o⟩
      cases o <;> simp [tip]
    rw [e, hN, sub_self]
  have z0 (j) : MvPolynomial.eval (y j) (comb P (c y)) = 0 := congrFun t0 (j, none)
  have z1 (j) (i) : MvPolynomial.eval (y j) (MvPolynomial.pderiv i (comb P (c y))) = 0 :=
    congrFun t0 (j, some i)
  have key : ∀ z ∈ Ω, 0 < MvPolynomial.eval z (comb P (c y)) ∨ ∃ j, ∃ g ∈ G, z = g (y j) := by
    intro z hz
    by_cases k : z ∈ K
    · exact .inl (far z k)
    · have : z ∈ ⋃ j, ⋃ g : G, g.1 '' Metric.ball (x j) (ε j) := by
        by_contra n; exact k ⟨hz, n⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp this
      obtain ⟨g, u, hu, rfl⟩ := Set.mem_iUnion.mp hj
      by_cases e : u = y j
      · exact .inr ⟨j, g.1, g.2, by rw [e]⟩
      · left
        rw [inv g.1 g.2]
        exact (bow j).2 (y j) (near j) (z0 j) (z1 j) u hu e
  have back : ∀ z, (∃ j, ∃ g ∈ G, z = g (y j)) → MvPolynomial.eval z (comb P (c y)) = 0 := by
    rintro z ⟨j, g, hg, rfl⟩
    rw [inv g hg, z0]
  refine ⟨fun z hz => ?_, fun z hz => ⟨fun e => ?_, back z⟩⟩
  · rcases key z hz with k | k
    · exact k.le
    · rw [back z k]
  · exact (key z hz).resolve_left (by rw [e]; exact lt_irrefl _)

theorem near [Finite G] (compact : IsCompact Ω) {D : ℕ} {f : Poly r} (hf : f ∈ fixed G D)
    (pos : ∀ z ∈ Ω, 0 ≤ MvPolynomial.eval z f) {x : Fin h → Fin r → ℝ}
    (zero : ∀ z ∈ Ω, MvPolynomial.eval z f = 0 ↔ ∃ j, ∃ g ∈ G, z = g (x j))
    (inner : ∀ j, x j ∈ interior Ω)
    (convex : ∀ j v, v ≠ 0 → 0 < bend f (x j) v)
    (ind : ∀ a : Fin h → ℝ, ∀ d : Fin h → Fin r → ℝ, ∃ Q : Poly r, Q.totalDegree ≤ D ∧
      isInvariant G Q ∧ ∀ j, MvPolynomial.eval (x j) Q = a j ∧
        ∀ i, MvPolynomial.eval (x j) (MvPolynomial.pderiv i Q) = d j i) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : ∀ j, y j ∈ Ω) (w : Orbits G Ω → ℝ),
      (∀ t ∈ univ.image fun j => orbitOf G Ω ⟨y j, hy j⟩, 0 < w t) →
      ∑ t ∈ univ.image fun j => orbitOf G Ω ⟨y j, hy j⟩, w t = 1 →
      least (target (univ.image fun j => orbitOf G Ω ⟨y j, hy j⟩) w) ≤ (D : ℕ∞) := by
  filter_upwards [certificate compact hf pos zero inner convex fun a => by
    obtain ⟨Q, h1, h2, h3⟩ := ind (fun j => a (j, none)) fun j i => a (j, some i)
    refine ⟨Q, ⟨h1, h2⟩, funext fun ⟨j, o⟩ => ?_⟩
    cases o with
    | none => exact (h3 j).1
    | some i => exact (h3 j).2 i] with y ⟨⟨F, hF, Fpos, Fzero⟩, free⟩ hy w hw tw
  refine at_most compact hw tw D (onOrbits_shown G Ω F hF.2 hF.1) (fun t => ?_) (fun t => ?_) fun v => ?_
  · obtain ⟨z, rfl⟩ := orbitOf_surjective G Ω t
    exact Fpos _ z.2
  · obtain ⟨z, rfl⟩ := orbitOf_surjective G Ω t
    rw [onOrbits_apply, Fzero _ z.2]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun j => ⟨fun ⟨g, hg, e⟩ => Quotient.sound ⟨g, hg, e.symm⟩,
      fun e => by
        obtain ⟨g, hg, e⟩ := Quotient.exact e
        exact ⟨g, hg, e.symm⟩⟩
  · obtain ⟨Q, hQ, e⟩ := free fun k => v (orbitOf G Ω ⟨y k.1, hy k.1⟩)
    refine ⟨_, onOrbits_shown G Ω Q hQ.2 hQ.1, fun t ht => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact congrFun e (j, none)

end FiniteMath.LostRandom
