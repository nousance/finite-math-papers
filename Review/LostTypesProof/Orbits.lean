module

public import FiniteMath.LostPrinciple.Free
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-!
# Orbits of a linear group in a compact set, and the functions that invariant polynomials give
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostOrbits

variable {σ : Type*} [Fintype σ]
set_option linter.unusedSectionVars false

/-- Two points of Ω lie in the same orbit. -/
def sameOrbit (G : Subgroup ((σ → ℝ) ≃ₗ[ℝ] (σ → ℝ))) (Ω : Set (σ → ℝ)) : Setoid Ω where
  r x y := ∃ g ∈ G, g x.1 = y.1
  iseqv :=
    { refl := fun _ => ⟨1, G.one_mem, rfl⟩
      symm := fun ⟨g, hg, h⟩ => ⟨g⁻¹, G.inv_mem hg, by rw [← h]; exact g.symm_apply_apply _⟩
      trans := fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨g' * g, G.mul_mem hg' hg, by rw [← h', ← h]; rfl⟩ }

def Orbits (G : Subgroup ((σ → ℝ) ≃ₗ[ℝ] (σ → ℝ))) (Ω : Set (σ → ℝ)) : Type _ :=
  Quotient (sameOrbit G Ω)

variable (G : Subgroup ((σ → ℝ) ≃ₗ[ℝ] (σ → ℝ))) (Ω : Set (σ → ℝ))

instance : TopologicalSpace (Orbits G Ω) :=
  inferInstanceAs (TopologicalSpace (Quotient (sameOrbit G Ω)))
instance : MeasurableSpace (Orbits G Ω) := borel _
instance : BorelSpace (Orbits G Ω) := ⟨rfl⟩

def orbitOf (x : Ω) : Orbits G Ω := Quotient.mk (sameOrbit G Ω) x

/-- The polynomial has the same value at x and g x. -/
def isInvariant (P : MvPolynomial σ ℝ) : Prop :=
  ∀ g ∈ G, ∀ x, MvPolynomial.eval (g x) P = MvPolynomial.eval x P

/-- The invariant polynomials of degree at most n, as functions of orbits. -/
def shown (n : ℕ) : Submodule ℝ C(Orbits G Ω, ℝ) where
  carrier := {f | ∃ P : MvPolynomial σ ℝ, P.totalDegree ≤ n ∧ isInvariant G P ∧
    ∀ x, f (orbitOf G Ω x) = MvPolynomial.eval x.1 P}
  add_mem' := by
    rintro f g ⟨P, dP, iP, eP⟩ ⟨Q, dQ, iQ, eQ⟩
    exact ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le dP dQ),
      fun h hh x => by rw [map_add, map_add, iP h hh, iQ h hh], fun p => by simp [eP, eQ]⟩
  zero_mem' := ⟨0, by simp, fun _ _ _ => by simp, by simp⟩
  smul_mem' := by
    rintro c f ⟨P, dP, iP, eP⟩
    exact ⟨MvPolynomial.C c * P, (MvPolynomial.totalDegree_mul _ _).trans (by simpa using dP),
      fun h hh x => by rw [map_mul, map_mul, iP h hh]; simp, fun p => by simp [eP]⟩

theorem orbitOf_surjective : Function.Surjective (orbitOf G Ω) := Quotient.mk_surjective

theorem orbits_compact (hΩ : IsCompact Ω) : CompactSpace (Orbits G Ω) := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  exact inferInstanceAs (CompactSpace (Quotient (sameOrbit G Ω)))

theorem eval_continuous (P : MvPolynomial σ ℝ) :
    Continuous fun p : σ → ℝ => MvPolynomial.eval p P := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

/-- An invariant polynomial as a function of orbits. -/
def onOrbits (P : MvPolynomial σ ℝ) (hP : isInvariant G P) : C(Orbits G Ω, ℝ) where
  toFun := Quotient.lift (fun x : Ω => MvPolynomial.eval x.1 P) (by
    rintro x y ⟨g, hg, h⟩
    simp only [← h, hP g hg])
  continuous_toFun := ((eval_continuous P).comp continuous_subtypeVal).quotient_lift _

@[simp] theorem onOrbits_apply (P : MvPolynomial σ ℝ) (hP : isInvariant G P) (x : Ω) :
    onOrbits G Ω P hP (orbitOf G Ω x) = MvPolynomial.eval x.1 P := rfl

theorem onOrbits_shown (P : MvPolynomial σ ℝ) (hP : isInvariant G P) {n : ℕ}
    (hn : P.totalDegree ≤ n) : onOrbits G Ω P hP ∈ shown G Ω n :=
  ⟨P, hn, hP, fun _ => rfl⟩

theorem shown_report : LostPrinciple.Report (shown G Ω) where
  finite n := by
    let L : C(Orbits G Ω, ℝ) →ₗ[ℝ] (Ω → ℝ) :=
      { toFun := fun f p => f (orbitOf G Ω p)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hL : Function.Injective L := fun f g h => by
      ext t
      obtain ⟨p, rfl⟩ := orbitOf_surjective G Ω t
      exact congrFun h p
    let E : MvPolynomial σ ℝ →ₗ[ℝ] (Ω → ℝ) :=
      { toFun := fun P p => MvPolynomial.eval p.1 P
        map_add' := fun _ _ => by funext p; simp
        map_smul' := fun _ _ => by funext p; simp }
    have le : (shown G Ω n).map L ≤ (MvPolynomial.restrictTotalDegree σ ℝ n).map E := by
      rintro _ ⟨f, ⟨P, dP, _, eP⟩, rfl⟩
      exact ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr dP, funext fun p => (eP p).symm⟩
    have : FiniteDimensional ℝ ((shown G Ω n).map L) := Submodule.finiteDimensional_of_le le
    exact LinearEquiv.finiteDimensional ((shown G Ω n).equivMapOfInjective L hL).symm
  mono := fun m n h f ⟨P, dP, r⟩ => ⟨P, dP.trans h, r⟩
  one := ⟨1, by simp, fun _ _ _ => by simp, by simp⟩
  mul := by
    rintro i j f g ⟨P, dP, iP, eP⟩ ⟨Q, dQ, iQ, eQ⟩
    exact ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add dP dQ),
      fun h hh x => by rw [map_mul, map_mul, iP h hh, iQ h hh], fun p => by simp [eP, eQ]⟩

/-- Points that finitely or infinitely many functions separate are closed. -/
theorem singletons {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {A : ℕ → Submodule ℝ C(K, ℝ)} {β : ℕ} (sep : LostPrinciple.separates A β) :
    MeasurableSingletonClass K := by
  have : T1Space K := by
    refine ⟨fun x => ?_⟩
    have : ({x} : Set K) = ⋂ f ∈ A β, {y | f y = f x} := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl f _
        rfl
      · intro H
        by_contra ne
        obtain ⟨f, hf, k⟩ := sep y x ne
        exact k (H f hf)
    rw [this]
    exact isClosed_biInter fun f _ => isClosed_eq f.continuous continuous_const
  infer_instance

end LostOrbits
