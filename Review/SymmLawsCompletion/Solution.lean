module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.CharZero.Defs
public import Review.SymmLawsCompletionProof.Main

@[expose] public section

/-! # A short completion

Companion to Paper 11 on prescribed entry counts, Lemma 5.1. The field is any field of
characteristic zero, in particular the complex numbers. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsCompletion
open Matrix Finset
open scoped Classical

variable {K : Type} [Field K] {N u : ℕ}

/-- `P` joined to a new principal block `A` with all crossing entries equal to `c`. -/
def join (P : Matrix (Fin N) (Fin N) K) (A : Matrix (Fin u) (Fin u) K) (c : K) :
    Matrix (Fin N ⊕ Fin u) (Fin N ⊕ Fin u) K :=
  Matrix.fromBlocks P (Matrix.of fun _ _ => c) (Matrix.of fun _ _ => c) A

/-- `h(P) = rk [P - c J, c 1]`, the rank already visible on the old rows. -/
def visible (P : Matrix (Fin N) (Fin N) K) (c : K) : ℕ :=
  (Matrix.fromCols (P - Matrix.of fun _ _ => c) (Matrix.of fun (_ : Fin N) (_ : Unit) => c)).rank

/-- The two symmetric models: entries off the diagonal in `L`, and a zero diagonal (`hollow = true`)
or a diagonal in `L`. -/
def Model (L : Finset K) (hollow : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A.IsSymm ∧ (∀ i j, i ≠ j → A i j ∈ L) ∧ ∀ i, if hollow then A i i = 0 else A i i ∈ L

/-- Lemma 5.1. As in Section 5.2, `c` is a letter, equal to zero if zero is a letter. The rank after
joining `u ≥ 3` vertices is at most `h(P) + u`, and some new block of the model attains this. -/
theorem completion [CharZero K] (L : Finset K) (hL : 2 ≤ L.card) (hollow : Bool) (c : K)
    (hc : c ∈ L) (h0 : (0:K) ∈ L → c = 0) (P : Matrix (Fin N) (Fin N) K) (hP : Model L hollow P)
    (hu : 3 ≤ u) :
    (∀ A : Matrix (Fin u) (Fin u) K, Model L hollow A → (join P A c).rank ≤ visible P c + u) ∧
    ∃ A : Matrix (Fin u) (Fin u) K, Model L hollow A ∧ (join P A c).rank = visible P c + u := by
  refine ⟨fun A _ => SymmLaws.join_upper P hP.1 A c, ?_⟩
  obtain ⟨A, h1, h2⟩ := SymmLaws.short_completion L hL hollow c hc h0 P hP.1 hu
  exact ⟨A, h1, le_antisymm (SymmLaws.join_upper P hP.1 A c) h2⟩

/-- The identity `h(P) = rk P` for `c = 0`, used in the alternating case. -/
theorem visible_zero (P : Matrix (Fin N) (Fin N) K) : visible P 0 = P.rank :=
  SymmLaws.visible_zero P

end FiniteMath.Verification.SymmLawsCompletion
