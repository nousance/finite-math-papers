module

public import Review.ExpansionProof.LinkFiberLow
public import Review.ExpansionProof.Chart

@[expose] public section

/-! # Counting reduced sign arrays and their signed repetitions -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Module Finset Expansion
open scoped Classical Matrix

variable {m n : ℕ}

/-- Number of distinct rows up to negation. -/
def types (A : Board m n) : ℕ :=
  Lift.numClasses (Submodule.span ℝ (Set.range A.col))

/-- Labelled arrays of rank d, with a row types and b column types. -/
def sector (m n d a b : ℕ) : ℕ :=
  count m n d fun A => types A = a ∧ types Aᵀ = b

/-- Number of signed partitions into a blocks. -/
def blocks (m a : ℕ) : ℕ := 2^(m-a) * Nat.stirlingSecond m a

/-- Possible column spans of a five-row rank-four array with five row types
and at least five column types. -/
def facets : Finset (Core.Space 5) :=
  (Correction.pool false 5).filter fun V =>
    finrank ℝ V = 4 ∧ Lift.numClasses V = 5 ∧ 10 ≤ (Core.accepted V).card

theorem mem_facets {V : Core.Space 5} :
    V ∈ facets ↔ Core.signSpan V = V ∧ finrank ℝ V = 4 ∧ Lift.numClasses V = 5 ∧
      10 ≤ (Core.accepted V).card := by
  rw [facets, mem_filter, Correction.mem_sign_pool]

/-- Arrays having b distinct columns up to sign, chosen from one subspace. -/
def distinctCount (V : Core.Space m) (b : ℕ) : ℕ :=
  ((univ : Finset (SignArray m b)).filter fun x =>
    fits V (signMatrix x) ∧ types (signMatrix x)ᵀ = b).card

end FiniteMath.Boundary.Links.Fiber
end
