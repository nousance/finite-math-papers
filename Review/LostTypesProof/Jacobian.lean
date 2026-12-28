module

public import Review.LostTypesProof.Reflections
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The sizes for a finite linear group with basic invariants
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace LostOrbits

variable {d : ℕ} {W : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))}

/-- Every open set contains a point that no element of W except 1 fixes. -/
theorem exists_free [Finite W] {U : Set (Fin d → ℝ)} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ x ∈ U, ∀ g ∈ W, g ≠ 1 → g x ≠ x := by
  let F (g : W) : Submodule ℝ (Fin d → ℝ) := LinearMap.ker (g.1.toLinearMap - LinearMap.id)
  have hF (g : W) (hg : g.1 ≠ 1) : F g ≠ ⊤ := by
    intro h
    apply hg
    ext1 x
    have : x ∈ F g := by rw [h]; trivial
    have := LinearMap.mem_ker.mp this
    exact sub_eq_zero.mp this
  have zero : volume (⋃ g : {g : W // g.1 ≠ 1}, (F g.1 : Set (Fin d → ℝ))) = 0 :=
    measure_iUnion_null fun g => Measure.addHaar_submodule _ _ (hF g.1 g.2)
  by_contra! H
  refine (hU.measure_pos volume ne).ne' (measure_mono_null (fun x hx => ?_) zero)
  obtain ⟨g, hg, g1, h⟩ := H x hx
  refine Set.mem_iUnion.mpr ⟨⟨⟨g, hg⟩, g1⟩, ?_⟩
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr h)

variable {r : ℕ} {f : Fin r → MvPolynomial (Fin d) ℝ}

/-- At a free point only the zero direction leaves all generators constant to first order. -/
theorem jacobian [Finite W] (gen : ∀ P, isInvariant W P → P ∈ Algebra.adjoin ℝ (Set.range f))
    {x v : Fin d → ℝ} (free : ∀ g ∈ W, g ≠ 1 → g x ≠ x)
    (h : ∀ i, HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • v) (f i)) 0 0) : v = 0 := by
  have := Fintype.ofFinite W
  by_contra hv
  obtain ⟨l, hl⟩ := exists_form
    (insert v ((univ.filter fun g : W => g.1 ≠ 1).image fun g => g.1 x - x)) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hv
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
        exact sub_ne_zero.mpr (free g.1 g.2 (Finset.mem_filter.mp hg).2))
  let L (y : Fin d → ℝ) : ℝ := ∑ i, l i * y i
  have Ladd (y z : Fin d → ℝ) (s : ℝ) : L (y + s • z) = L y + s * L z := by
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  let P : MvPolynomial (Fin d) ℝ := ∏ g : W, (MvPolynomial.C (L x) - form l g.1)
  have eP (y : Fin d → ℝ) : MvPolynomial.eval y P = ∏ g : W, (L x - L (g.1 y)) := by
    simp only [P, map_prod, map_sub, MvPolynomial.eval_C, eval_form, L]
  have inv : isInvariant W P := by
    intro g hg y
    rw [eP, eP]
    exact Equiv.prod_comp (Equiv.mulRight (⟨g, hg⟩ : W)) fun h : W => (L x - L (h.1 y))
  have flat (Q : MvPolynomial (Fin d) ℝ) (hQ : Q ∈ Algebra.adjoin ℝ (Set.range f)) :
      HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • v) Q) 0 0 := by
    induction hQ using Algebra.adjoin_induction with
    | mem Q hQ =>
      obtain ⟨i, rfl⟩ := hQ
      exact h i
    | algebraMap a => simpa using hasDerivAt_const (0:ℝ) a
    | add P Q _ _ hP hQ => 
      have := hP.add hQ
      rw [add_zero] at this
      simp only [map_add]
      exact this
    | mul P Q _ _ hP hQ => 
      have := hP.mul hQ
      rw [zero_mul, mul_zero, add_zero] at this
      simp only [map_mul]
      exact this
  have h1 := flat P (gen P inv)
  let R (s : ℝ) : ℝ := ∏ g ∈ univ.erase (1 : W), (L x - L (g.1 (x + s • v)))
  have e : (fun s : ℝ => MvPolynomial.eval (x + s • v) P) = fun s => (-(s * L v)) * R s := by
    funext s
    rw [eP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : W))]
    congr 1
    change L x - L (x + s • v) = _
    rw [Ladd]
    ring
  have hR : DifferentiableAt ℝ R 0 := by
    have : R = fun s => ∏ g ∈ univ.erase (1 : W), (L x - (L (g.1 x) + s * L (g.1 v))) := by
      funext s
      simp only [R, map_add, map_smul, Ladd]
    rw [this]
    fun_prop
  have h2 : HasDerivAt (fun s : ℝ => (-(s * L v)) * R s) (-(L v) * R 0) 0 := by
    have a : HasDerivAt (fun s : ℝ => -(s * L v)) (-(L v)) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).mul_const (L v)).neg
      rw [one_mul] at this
      exact this
    have := a.mul hR.hasDerivAt
    simp only [zero_mul, neg_zero, add_zero] at this
    exact this
  rw [e] at h1
  have h3 := h1.unique h2
  have h4 : L v ≠ 0 := hl v (Finset.mem_insert_self _ _)
  have h5 : R 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun g hg k => ?_
    refine hl (g.1 x - x) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, ?_, rfl⟩)) ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_erase.mp hg).1 ?_⟩
      exact Subtype.ext h
    · rw [zero_smul, add_zero] at k
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (sub_eq_zero.mp k).symm
  exact mul_ne_zero (neg_ne_zero.mpr h4) h5 h3.symm

theorem eval_contDiff (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ 1 fun p : Fin d → ℝ => MvPolynomial.eval p P := by
  simp only [MvPolynomial.eval_eq']
  exact ContDiff.sum fun m _ => contDiff_const.mul
    (contDiff_prod fun i _ => (contDiff_apply ℝ (fun _ : Fin d => ℝ) i).pow _)

/-- The values of d generators fill a neighbourhood. -/
theorem interior_values [Finite W] {f : Fin d → MvPolynomial (Fin d) ℝ}
    (gen : ∀ P, isInvariant W P → P ∈ Algebra.adjoin ℝ (Set.range f)) {Ω : Set (Fin d → ℝ)}
    (hΩ : (interior Ω).Nonempty) :
    (interior ((fun x i => MvPolynomial.eval x (f i)) '' Ω)).Nonempty := by
  obtain ⟨x, hx, free⟩ := exists_free (W := W) isOpen_interior hΩ
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => MvPolynomial.eval x (f i)
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => eval_contDiff (f i)
  have st : HasStrictFDerivAt F (fderiv ℝ F x) x := hF.contDiffAt.hasStrictFDerivAt
    (hF.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
  have inj : Function.Injective (fderiv ℝ F x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => jacobian gen free fun i => ?_
    have line : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
      rw [one_smul] at this
      exact this
    have hd : HasFDerivAt F (fderiv ℝ F x) (x + (0:ℝ) • v) := by simpa using st.hasFDerivAt
    have := hasDerivAt_pi.mp (hd.comp_hasDerivAt (0:ℝ) line) i
    rw [hv] at this
    exact this
  have surj : (fderiv ℝ F x).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)
  have nhds := st.map_nhds_eq_of_surj surj
  refine ⟨F x, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← nhds]
  exact Filter.image_mem_map (mem_interior_iff_mem_nhds.mp hx)

/-- The sizes for a finite linear group with d homogeneous generators of the invariants. -/
theorem basic_sizes [Finite W] {f : Fin d → MvPolynomial (Fin d) ℝ} {e : Fin d → ℕ} {D : ℕ}
    (inv : ∀ i, isInvariant W (f i)) (hom : ∀ i, homogeneous (f i) (e i)) (pos : ∀ i, 1 ≤ e i)
    (gen : ∀ P, isInvariant W P → P ∈ Algebra.adjoin ℝ (Set.range f))
    (max : ∀ i, e i ≤ D) (attained : ∃ i, e i = D) {Ω : Set (Fin d → ℝ)} (cpt : IsCompact Ω)
    (hΩ : (interior Ω).Nonempty) (h : ℕ) (hh : 0 < h) (n : ℕ) :
    (LostPrinciple.tellsBounded (shown W Ω) h n ↔ D * (2*h-1) ≤ n) ∧
    (LostPrinciple.tellsAny (shown W Ω) h n ↔ 2*D*h ≤ n) := by
  have := orbits_compact W Ω cpt
  let g (i : Fin d) : C(Orbits W Ω, ℝ) := onOrbits W Ω (f i) (inv i)
  have val (a : Fin d → ℕ) (x : Ω) :
      (∏ i, g i ^ a i) (orbitOf W Ω x) = ∏ i, MvPolynomial.eval x.1 (f i) ^ a i := by simp [g]
  have eq : shown W Ω = LostPrinciple.monomials g e := by
    funext n
    apply le_antisymm
    · rintro k ⟨P, dP, iP, eP⟩
      have hP := gen P iP
      rw [Algebra.adjoin_range_eq_range_aeval] at hP
      obtain ⟨Q, rfl⟩ := hP
      have : k = ∑ m ∈ Q.support with ∑ i, m i * e i ≤ n, Q.coeff m • ∏ i, g i ^ m i := by
        ext t
        obtain ⟨x, rfl⟩ := orbitOf_surjective W Ω t
        rw [eP]
        refine (truncated hom Q dP x.1).trans ?_
        rw [sum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_apply, val, smul_eq_mul]
      rw [this]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨m, (Finset.mem_filter.mp hm).2, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨∏ i, f i ^ a i, ?_, fun g hg x => ?_, fun x => ?_⟩
      · refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ ha)
        refine Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
        exact Nat.mul_le_mul_left _ (homogeneous_degree (hom i))
      · simp only [map_prod, map_pow, inv _ g hg]
      · rw [val]
        simp
  have inj : ∀ x y : Orbits W Ω, (∀ i, g i x = g i y) → x = y := by
    intro x y H
    obtain ⟨x, rfl⟩ := orbitOf_surjective W Ω x
    obtain ⟨y, rfl⟩ := orbitOf_surjective W Ω y
    by_contra ne
    obtain ⟨P, iP, nP⟩ := finite_separates (W := W) x.1 y.1
      fun ⟨g, hg, h⟩ => ne (Quotient.sound ⟨g, hg, h⟩)
    apply nP
    have hP := gen P iP
    clear nP iP
    induction hP using Algebra.adjoin_induction with
    | mem Q hQ =>
      obtain ⟨i, rfl⟩ := hQ
      exact H i
    | algebraMap r => simp
    | add P Q _ _ hP hQ => rw [map_add, map_add, hP, hQ]
    | mul P Q _ _ hP hQ => rw [map_mul, map_mul, hP, hQ]
  have : MeasurableSingletonClass (Orbits W Ω) :=
    singletons (LostPrinciple.monomials_separate g max inj)
  have inner : (interior (Set.range fun (x : Orbits W Ω) (i : Fin d) => g i x)).Nonempty := by
    convert interior_values gen hΩ using 2
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨x, rfl⟩ := orbitOf_surjective W Ω t
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨orbitOf W Ω ⟨x, hx⟩, rfl⟩
  rw [eq]
  exact (LostPrinciple.free_interior g e D pos max attained inj inner h hh n).2

end LostOrbits
