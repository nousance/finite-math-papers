module

public import Review.BinaryProductProof.FrontDefs
public import Review.BinaryProductProof.PolytopeDual

@[expose] public section

/-! # Definitions for the extremal polytopes

The definitions of the proof modules after `FrontConfig`: `FrontCut` and `FrontComplete` (tight
configurations), `FrontApex`, `FrontDual` and `FrontTable` (the table of a graph), `FrontChain`
(triangles from facets), `FrontHanner` (prism and bipyramid) and `FrontStandard` (standard sets
as in the paper). This file has no theorem. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

section Config
variable {m : ℕ} {X : Type}

/-! ## Tight configurations -/

/-- The set `N`: on the points where the first function is one, `φ_l` is not a combination of
`1` and of the functions between the first one and `φ_l`. -/
def directions (φ : Fin (m+1) → X → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun l => (fun x : {x | φ 0 x = 1} => φ l.succ x.val) ∉
    Submodule.span ℝ ({1} ∪ {g | ∃ j < l, g = fun x : {x | φ 0 x = 1} => φ j.succ x.val})

variable [Fintype X] {Φ : Set (X → ℝ)}

/-- Equality in both bounds, for one triangle and the lexicographic order. -/
structure TightAt (Φ : Set (X → ℝ)) (φ : Fin m → X → ℝ) : Prop where
  points : Fintype.card X = cl (graph (lex m) φ) Finset.univ
  functions : Φ.ncard = 2 * cl (graph (lex m) φ)ᶜ Finset.univ

/-- There is a triangle, and for every triangle at every point both bounds are equalities and
the graph is a threshold graph. The paper calls this fully tight. -/
structure Tight (m : ℕ) (Φ : Set (X → ℝ)) : Prop extends Config m Φ where
  flag : ∃ φ : Fin m → X → ℝ, Flag Φ φ
  tight : ∀ φ : Fin m → X → ℝ, Flag Φ φ → TightAt Φ φ
  threshold : ∀ φ : Fin m → X → ℝ, Flag Φ φ → Threshold (graph (lex m) φ)

def Isolated {V : Type} (G : SimpleGraph V) : Prop := ∃ v, ∀ w, ¬ G.Adj v w

/-- The function that is one at `r` and zero at the other points is a combination. -/
def Apex (Φ : Set (X → ℝ)) (r : X) : Prop := (Pi.single r 1 : X → ℝ) ∈ Submodule.span ℝ Φ

/-! ## Tables -/

/-- The table of a configuration: `Φ` consists of the functions of the stable sets with both
signs, after sign changes of the points. -/
def IsTable (Φ : Set (X → ℝ)) (G : SimpleGraph (Fin m)) : Prop :=
  ∃ (e : X ≃ {K : Finset (Fin m) // G.IsClique ↑K}) (r : X → ℝ), (∀ x, r x = 1 ∨ r x = -1) ∧
    ∀ g : X → ℝ, g ∈ Φ ↔ ∃ (I : Finset (Fin m)) (s : ℝ), G.IsIndepSet ↑I ∧ (s = 1 ∨ s = -1) ∧
      ∀ x, 1 - 2 * g x = s * r x * (1 - 2 * ((e x).val ∩ I).card)

/-- The other side: the functions that vanish at `p`, with the points as functions. -/
def dual (Φ : Set (X → ℝ)) (p : X) : Set ({φ : X → ℝ | φ ∈ Φ ∧ φ p = 0} → ℝ) :=
  {g | ∃ x : X, (g = fun φ => φ.val x) ∨ g = fun φ => 1 - φ.val x}

/-! ## Triangles from facets -/

/-- Every nonnegative function in the span is a combination with nonnegative coefficients. -/
def Conic (Ψ : Set (X → ℝ)) : Prop := ∀ f ∈ Submodule.span ℝ Ψ, (∀ x, 0 ≤ f x) →
  ∃ c : (X → ℝ) →₀ ℝ, (∀ g, 0 ≤ c g) ∧ ↑c.support ⊆ Ψ ∧ f = c.sum fun g t => t • g
end Config

/-! ## Prism and bipyramid, as in the statement file -/

section Polytopes
open SignProjection.Polytope
variable {d : ℕ}

def extend (x : Space d) (t : ℝ) : Space (d+1) := Fin.snoc (α := fun _ => ℝ) x t

def prismOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  {z | ∃ x ∈ Q, ∃ t ∈ Icc (-1 : ℝ) 1, z = extend x t}

def bipyramidOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  convexHull ℝ ({z | ∃ x ∈ Q, z = extend x 0} ∪ {z | ∃ t ∈ Icc (-1 : ℝ) 1, z = extend 0 t})
end Polytopes

/-! ## Standard sets, as in the statement files -/

section Standard
variable {m : ℕ} {X : Type}

def LexLess (I J : Finset (Fin m)) : Prop := ∃ i ∈ I, i ∉ J ∧ ∀ j ∈ symmDiff I J, i ≤ j
def ColexLess (I J : Finset (Fin m)) : Prop := ∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, i ≤ j

def Before (r : Finset (Fin m) → Finset (Fin m) → Prop) (I J : Finset (Fin m)) : Prop :=
  I.card < J.card ∨ I.card = J.card ∧ r I J

def Standard (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → ℝ)
    (I : Finset (Fin m)) : Prop :=
  monomial z I ∉ Submodule.span ℝ (monomial z '' {J | Before r J I})
end Standard

end SignProjection.Front
