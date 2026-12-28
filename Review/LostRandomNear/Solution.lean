module

public import Review.LostNearProof.Near
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# A report that identifies all mixtures on given orbits also does so for nearby orbits

A group G acts linearly on a real coordinate space, and K is the set of G-orbits in a
compact set Ω. In the application Ω is a compact convex set, invariant under G, with 0 in its
interior. A report of size n shows of a Borel probability law on K exactly the
integrals of the G-invariant polynomials of degree at most n.
-/

noncomputable section
open MeasureTheory
open scoped Classical Topology
namespace FiniteMath.Verification.LostRandomNear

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

/-- The second derivative of f at x is positive definite. -/
def definite (f : MvPolynomial (Fin r) ℝ) (x : Fin r → ℝ) : Prop :=
  ∀ v : Fin r → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j *
    MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))

/-- Let f in `A D` be nonnegative on Ω with zero set exactly the orbits of the points x j. Let the
x j be interior points of Ω, let the second derivative of f be positive definite there, and let the
values and first derivatives at the x j be independent on `A D`, that is, they can be prescribed
freely. Then for all points y j in Ω near the x j and all positive weights, the least size for the
orbits of the y j is at most D. -/
theorem near [Finite G] (compact : IsCompact Ω) {h D : ℕ} {f : MvPolynomial (Fin r) ℝ}
    (degree : f.totalDegree ≤ D) (invariant : isInvariant G f)
    (pos : ∀ z ∈ Ω, 0 ≤ MvPolynomial.eval z f) {x : Fin h → Fin r → ℝ}
    (zero : ∀ z ∈ Ω, MvPolynomial.eval z f = 0 ↔ ∃ j, ∃ g ∈ G, z = g (x j))
    (inner : ∀ j, x j ∈ interior Ω) (convex : ∀ j, definite f (x j))
    (independent : ∀ (a : Fin h → ℝ) (d : Fin h → Fin r → ℝ), ∃ Q : MvPolynomial (Fin r) ℝ,
      Q.totalDegree ≤ D ∧ isInvariant G Q ∧ ∀ j, MvPolynomial.eval (x j) Q = a j ∧
        ∀ i, MvPolynomial.eval (x j) (MvPolynomial.pderiv i Q) = d j i) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : ∀ j, y j ∈ Ω) (w : Orbits G Ω → ℝ),
      (∀ t ∈ Finset.univ.image fun j => orbitOf G Ω ⟨y j, hy j⟩, 0 < w t) →
      ∑ t ∈ Finset.univ.image fun j => orbitOf G Ω ⟨y j, hy j⟩, w t = 1 →
      size (target (Finset.univ.image fun j => orbitOf G Ω ⟨y j, hy j⟩) w) ≤ (D : ℕ∞) :=
  LostRandom.near compact ⟨degree, invariant⟩ pos zero inner convex independent

end FiniteMath.Verification.LostRandomNear
