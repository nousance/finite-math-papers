module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# The two visible blocks and the residual columns

The normalized lattice columns are used for parity. The rational matrix
is retained for rank and for the affine event being conditioned upon.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N : Type} {k r n : ℕ}

abbrev Visible (k r : ℕ) := Fin k ⊕ Fin r
abbrev Split (I : Type) (k r n : ℕ) := Fin k ⊕ Fin r ⊕ Fin n ≃ I

/-- Original labels of the two parity bases. -/
def index (e : Split I k r n) (i : Visible k r) : I :=
  e (Sum.map id Sum.inl i)

/-- Original labels outside the two parity bases. -/
def rest (e : Split I k r n) (j : Fin n) : I :=
  e (.inr (.inr j))

lemma index_inj (e : Split I k r n) : Function.Injective (index e) := by
  intro i j h
  have hh := e.injective h
  cases i <;> cases j <;> simp_all [Sum.map]

/-- The matrix left after removing both blocks, over the original field. -/
def residual (A : Matrix N I ℚ) (e : Split I k r n) : Matrix N (Fin n) ℚ :=
  A.submatrix id (rest e)

/-- Rank of the residual parity columns in the full lattice, before
any renormalization of the residual matrix. -/
def parityRank (a : I → Fin k → ℤ) (e : Split I k r n) : ℕ :=
  Module.finrank Bit (Submodule.span Bit (Set.range (right e (residue 2 ∘ a))))

variable [Fintype I]

/-- An unrestricted sign pattern x hits the specified affine target. -/
def hits (A : Matrix N I ℚ) (b : N → ℚ) (x : I → Bit) : Prop :=
  A.mulVec (fun i => (sign (x i) : ℚ)) = b

/-- Distribution on the two visible blocks conditional on the specified
affine event. It is used only when there is at least one solution. -/
def law (A : Matrix N I ℚ) (b : N → ℚ) (e : Split I k r n)
    (w : Visible k r → Bit) : ℝ :=
  (∑ x : I → Bit, if hits A b x ∧ x ∘ index e = w then (1 : ℝ) else 0) /
    (∑ x : I → Bit, if hits A b x then (1 : ℝ) else 0)

/-- Every visible pattern carrying positive mass comes from a hit. -/
def supported (A : Matrix N I ℚ) (b : N → ℚ) (e : Split I k r n)
    (μ : (Visible k r → Bit) → ℝ) : Prop :=
  ∀ w, 0 < μ w → ∃ x, hits A b x ∧ x ∘ index e = w

end LazyWalk.Exact
