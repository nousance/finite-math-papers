module

public import Review.WalkExtraProof.Dyadic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

/-!
# Balancing two column bases by doubling and halving

A real matrix C has full row rank t. Choose two sets of t independent columns.
Multiplying single columns by powers of two, with integer exponents, one can bring the
orthogonal projection onto the row space into a balanced position: its diagonal
entries at the columns belonging to exactly one of the two bases lie in [1/6, 5/6].
-/

noncomputable section
namespace FiniteMath.Verification.WalkBalance

open Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

/-- The span of the rows, as a subspace of Euclidean space. -/
def rowSpace (A : Matrix (Fin t) J ℝ) : Submodule ℝ (EuclideanSpace ℝ J) :=
  Submodule.span ℝ (Set.range fun i => WithLp.toLp 2 (A i))

/-- The matrix of the orthogonal projection onto the row space. Its column j is the
projection of the j-th coordinate vector. -/
def projection (A : Matrix (Fin t) J ℝ) : Matrix J J ℝ :=
  Matrix.of fun i j => (rowSpace A).starProjection (EuclideanSpace.single j 1) i

/-- The columns indexed by B form a basis of the t-dimensional column space. -/
def ColumnBasis (C : Matrix (Fin t) J ℝ) (B : Finset J) : Prop :=
  B.card = t ∧ LinearIndependent ℝ (fun j : B => C.col j)

/-- The balancing lemma with its own constants. -/
theorem balancing (C : Matrix (Fin t) J ℝ) (B₁ B₂ : Finset J)
    (h₁ : ColumnBasis C B₁) (h₂ : ColumnBasis C B₂) :
    ∃ z : J → ℤ, ∀ j ∈ symmDiff B₁ B₂,
      1/6 ≤ projection (C * diagonal fun i => (2:ℝ)^(z i)) j j ∧
      projection (C * diagonal fun i => (2:ℝ)^(z i)) j j ≤ 5/6 := by
  obtain ⟨u, hu, ru⟩ := WalkExtra.basis_embedding h₁.1 h₁.2
  obtain ⟨v, hv, rv⟩ := WalkExtra.basis_embedding h₂.1 h₂.2
  obtain ⟨z, hz⟩ := WalkExtra.dyadic_balance hu hv
  refine ⟨z, fun j hj => ?_⟩
  have hmem : j ∈ LazyWalk.Exact.exposed u v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    rw [ru, rv]
    rcases Finset.mem_symmDiff.mp hj with h | h <;> tauto
  have hr := LazyWalk.Exact.rank_eq_of_goodBasis _
    (LazyWalk.Exact.goodBasis_scaled hu (WalkExtra.twos_pos z))
  have he : projection (C * diagonal fun i => (2:ℝ)^(z i)) j j =
      LazyWalk.Exact.rowProj (C * diagonal (WalkExtra.twos z)) j j :=
    WalkExtra.rowProj_eq _ hr j j
  rw [he]
  exact hz j hmem

end FiniteMath.Verification.WalkBalance
