module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Pairs of independent directions

Pair the nonzero columns, allowing either sign within each pair. The
unpaired columns may be arbitrary in number but must all vanish.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

/-- A rank-k matrix with k disjoint pairs of equal or opposite columns,
one independent representative from each pair and zeros everywhere else.
This includes the zero matrix, with an empty family of pairs. -/
def Paired {I N : Type} [Fintype I] (A : Matrix N I ℚ) : Prop :=
  ∃ e : Fin A.rank × Bool ↪ I,
    LinearIndependent ℚ (fun i => A.col (e (i, false))) ∧
    (∀ i, A.col (e (i, true)) = A.col (e (i, false)) ∨
      A.col (e (i, true)) = -A.col (e (i, false))) ∧
    ∀ j, j ∉ Set.range e → A.col j = 0

end LazyWalk.Exact
