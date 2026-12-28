module

public import Review.LostRandomProof.Targets
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# When a report identifies all mixtures on given orbits

A group G acts linearly on a real coordinate space, and K is the set of G-orbits in a
compact set Ω. In the application Ω is a compact convex set, invariant under G, with 0 in its
interior. A report of size n shows of a Borel probability law on K exactly the
integrals of the G-invariant polynomials of degree at most n.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteMath.Verification.LostRandomTargets

variable {σ : Type*} [Fintype σ]

/-- Two points of Ω lie in the same orbit. -/
def sameOrbit (G : Subgroup ((σ → ℝ) ≃ₗ[ℝ] (σ → ℝ))) (Ω : Set (σ → ℝ)) : Setoid Ω where
  r x y := ∃ g ∈ G, g x.1 = y.1
  iseqv :=
    { refl := fun _ => ⟨1, G.one_mem, rfl⟩
      symm := fun ⟨g, hg, h⟩ => ⟨g⁻¹, G.inv_mem hg, by rw [← h]; exact g.symm_apply_apply _⟩
      trans := fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨g' * g, G.mul_mem hg' hg, by rw [← h', ← h]; rfl⟩ }

/-- The orbits of points of Ω, with the quotient topology and its Borel sets. -/
def Orbits (G : Subgroup ((σ → ℝ) ≃ₗ[ℝ] (σ → ℝ))) (Ω : Set (σ → ℝ)) : Type _ :=
  Quotient (sameOrbit G Ω)

variable (G : Subgroup ((σ → ℝ) ≃ₗ[ℝ] (σ → ℝ))) (Ω : Set (σ → ℝ))

instance : TopologicalSpace (Orbits G Ω) :=
  inferInstanceAs (TopologicalSpace (Quotient (sameOrbit G Ω)))
instance : MeasurableSpace (Orbits G Ω) := borel _

/-- The orbit of a point. -/
def orbitOf (x : Ω) : Orbits G Ω := Quotient.mk (sameOrbit G Ω) x

/-- The polynomial takes the same value at x and at g x. -/
def isInvariant (P : MvPolynomial σ ℝ) : Prop :=
  ∀ g ∈ G, ∀ x, MvPolynomial.eval (g x) P = MvPolynomial.eval x P

/-- The space `A n`: the G-invariant polynomials of degree at most n, as functions of orbits. -/
def invariants (n : ℕ) : Set C(Orbits G Ω, ℝ) :=
  {f | ∃ P : MvPolynomial σ ℝ, P.totalDegree ≤ n ∧ isInvariant G P ∧
    ∀ x, f (orbitOf G Ω x) = MvPolynomial.eval x.1 P}

variable {G Ω}

/-- The law that gives weight w t to each orbit t in the finite set S. -/
def target (S : Finset (Orbits G Ω)) (w : Orbits G Ω → ℝ) : Measure (Orbits G Ω) :=
  ∑ t ∈ S, ENNReal.ofReal (w t) • Measure.dirac t

/-- The law μ agrees on `A n` with no other law. -/
def identifies (n : ℕ) (μ : Measure (Orbits G Ω)) : Prop :=
  ∀ ν : Measure (Orbits G Ω), IsProbabilityMeasure ν →
    (∀ f ∈ invariants G Ω n, ∫ t, f t ∂ν = ∫ t, f t ∂μ) → ν = μ

/-- The least such n, infinite if there is none. -/
def size (μ : Measure (Orbits G Ω)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : identifies n μ), (n : ℕ∞)

variable {r : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}

/-- Part 1: if S is contained in S', then for all positive weights the least n for S is at
most the least n for S'. -/
theorem monotone [Finite G] (compact : IsCompact Ω) {S S' : Finset (Orbits G Ω)} (sub : S ⊆ S')
    {w w' : Orbits G Ω → ℝ} (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1)
    (hw' : ∀ t ∈ S', 0 < w' t) (tw' : ∑ t ∈ S', w' t = 1) :
    size (target S w) ≤ size (target S' w') :=
  LostRandom.monotone compact sub hw tw hw' tw'

/-- Part 1: the least n does not depend on the positive weights. -/
theorem weights [Finite G] (compact : IsCompact Ω) {S : Finset (Orbits G Ω)}
    {w w' : Orbits G Ω → ℝ} (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1)
    (hw' : ∀ t ∈ S, 0 < w' t) (tw' : ∑ t ∈ S, w' t = 1) :
    size (target S w) = size (target S w') :=
  le_antisymm (LostRandom.monotone compact le_rfl hw tw hw' tw') (LostRandom.monotone compact le_rfl hw' tw' hw tw)

/-- Part 2: if no nonzero f in `A n` is nonnegative and vanishes on S, then the least size
exceeds n. -/
theorem more_than [Finite G] (hr : 1 ≤ r) (compact : IsCompact Ω) (inner : (interior Ω).Nonempty)
    {S : Finset (Orbits G Ω)} {w : Orbits G Ω → ℝ} (hw : ∀ t ∈ S, 0 < w t)
    (tw : ∑ t ∈ S, w t = 1) (n : ℕ)
    (H : ∀ f ∈ invariants G Ω n, (∀ t, 0 ≤ f t) → (∀ t ∈ S, f t = 0) → f = 0) :
    (n : ℕ∞) < size (target S w) :=
  LostRandom.more_than hr compact inner hw tw n H

/-- Part 3: if some f in `A n` is nonnegative with zero set exactly S and the values at the
orbits in S can be prescribed freely on `A n`, then the least size is at most n. -/
theorem at_most [Finite G] (compact : IsCompact Ω) {S : Finset (Orbits G Ω)}
    {w : Orbits G Ω → ℝ} (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1) (n : ℕ)
    {f : C(Orbits G Ω, ℝ)} (hf : f ∈ invariants G Ω n) (pos : ∀ t, 0 ≤ f t)
    (zero : ∀ t, f t = 0 ↔ t ∈ S)
    (independent : ∀ v : Orbits G Ω → ℝ, ∃ g ∈ invariants G Ω n, ∀ t ∈ S, g t = v t) :
    size (target S w) ≤ n :=
  LostRandom.at_most compact hw tw n hf pos zero independent

end FiniteMath.Verification.LostRandomTargets
