module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# Reaching exact rank by changing the diagonal

Section 8 of Paper 11. The argument of Lemma 2.4 of OpenAI's 3 October 2026
preprint on symmetric Bernoulli matrices extends to arbitrary target rank.
Here the diagonal choices can vary with the position and the base matrix.
-/

noncomputable section

open scoped Classical
open Matrix Finset

namespace FiniteMath.Verification.SymmDiagonal

variable {n : ℕ} {K : Type} [Field K]

/-- A nonzero change at a diagonal position seen by a kernel vector raises rank by one. -/
theorem rank_add_single (M : Matrix (Fin n) (Fin n) K) (hM : M.IsSymm)
    {v : Fin n → K} (hv : M *ᵥ v = 0) {i : Fin n} (hi : v i ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (M + Matrix.single i i c).rank = M.rank + 1 := by
  sorry

/-- Starting at any choice of rank at most t, one can reach rank t by diagonal choices. -/
theorem choose_diagonal {n : ℕ} {K : Type} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsSymm)
    (f : Fin n → Bool → K) (hf : ∀ i, f i false ≠ f i true)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ n)
    (low : (A + Matrix.diagonal (fun i => f i (x i))).rank ≤ t) :
    ∃ y : Fin n → Bool, (A + Matrix.diagonal (fun i => f i (y i))).rank = t := by
  sorry

/-- The mass of a rank event after a random choice of a base matrix and of diagonal entries.
The final function tests the rank. Only the conditional diagonal probabilities need normalize. -/
def rankMass {n : ℕ} {K U : Type} [Field K] [Fintype U]
    (A : U → Matrix (Fin n) (Fin n) K) (c : U → ℝ)
    (f : U → Fin n → Bool → K) (w : U → Fin n → Bool → ℝ)
    (event : ℕ → Prop) : ℝ :=
  ∑ u, c u * ∑ x : Fin n → Bool,
    if event (A u + Matrix.diagonal (fun i => f u i (x i))).rank
    then ∏ i, w u i (x i) else 0

/-- Any conditional product law on the two choices per diagonal place can transfer
cumulative rank to exact rank. The base matrix can have an arbitrary finite law. -/
theorem cumulative_to_exact {n : ℕ} {K U : Type} [Field K] [Fintype U]
    (A : U → Matrix (Fin n) (Fin n) K) (hA : ∀ u, (A u).IsSymm)
    (c : U → ℝ) (hc : ∀ u, 0 ≤ c u)
    (f : U → Fin n → Bool → K) (hf : ∀ u i, f u i false ≠ f u i true)
    (w : U → Fin n → Bool → ℝ)
    (hw : ∀ u i b, 0 ≤ w u i b) (hn : ∀ u i, ∑ b, w u i b = 1)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hb : ∀ u i b, d i ≤ w u i b)
    (t : ℕ) (ht : t ≤ n) :
    (∏ i, d i) * rankMass A c f w (fun s => s ≤ t) ≤
      rankMass A c f w (fun s => s = t) := by
  sorry

/-- At a common diagonal bias p, each choice has mass at least min(p,1-p). -/
theorem bernoulli_diagonal {n : ℕ} {K U : Type} [Field K] [Fintype U]
    (A : U → Matrix (Fin n) (Fin n) K) (hA : ∀ u, (A u).IsSymm)
    (c : U → ℝ) (hc : ∀ u, 0 ≤ c u)
    (f : U → Fin n → Bool → K) (hf : ∀ u i, f u i false ≠ f u i true)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ) (ht : t ≤ n) :
    (min p (1-p)) ^ n *
        rankMass A c f (fun _ _ b => if b then p else 1-p) (fun s => s ≤ t) ≤
      rankMass A c f (fun _ _ b => if b then p else 1-p) (fun s => s = t) := by
  sorry

end FiniteMath.Verification.SymmDiagonal

end
