module

public import FiniteMath.Shift.ShiftSharp
public import FiniteMath.ExactWalk.StrictShift

@[expose] public section

/-!
# When does the origin maximize every lazy sum?

Each column is independently added with probability p, subtracted with
probability p and skipped with probability 1−2p. Among all probabilities
0 ≤ p ≤ 1/2, the origin always attains maximal mass exactly when p ≤ 1/4.
Above this threshold a single row of powers of two suffices to witness failure.
-/

noncomputable section
namespace FiniteMath.Review.Shift

open scoped Classical

/-- The two residues modulo two encode the two directions. -/
abbrev Bit := ZMod 2

/-- A step is either a stay or one of the two directions. -/
abbrev Step := Option Bit

/-- Residues 0 and 1 represent −1 and +1 respectively. -/
def sign (x : Bit) : ℤ := 2 * (x.val : ℤ) - 1

/-- Signed displacement of a step, including zero for a stay. -/
def jump : Step → ℤ
  | none => 0
  | some x => sign x

/-- Probability of each step for 0 ≤ p ≤ 1/2. The total chance to move is 2p. -/
def weight (p : ℝ) : Step → ℝ
  | none => 1 - 2 * p
  | some _ => p

/-- Probability that the independent steps along the columns of A sum to b. -/
def atom {I N : Type} [Fintype I] [Fintype N] (p : ℝ) (A : Matrix N I ℚ) (b : N → ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℚ)) = b then 1 else 0)

/-- The one-row matrix with entries 1, 2, 4, …, 2^(n−1) in that order. -/
def binaryRow (n : ℕ) : Matrix Unit (Fin n) ℚ :=
  Matrix.of fun _ i => 2 ^ i.val

private theorem atom_zero {I N : Type} [Fintype I] [Fintype N] (p : ℝ) (A : Matrix N I ℚ) :
    atom p A 0 = LazyWalk.lazyMass p A := by
  change (∑ y : I → LazyWalk.Step, (∏ i, LazyWalk.weight p (y i)) *
    (if A.mulVec (fun i => (LazyWalk.jump (y i) : ℚ)) = 0 then 1 else 0)) = _
  unfold LazyWalk.lazyMass
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp_all

/-- At the endpoint with probability 1/2 of a stay, zero maximizes the mass. -/
theorem quarter {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ) :
    atom (1/4) A b ≤ atom (1/4) A 0 := by
  rw [atom_zero]
  exact LazyWalk.lazy_shift_quarter le_rfl A b

/-- For every admissible p above 1/4, some positive length gives strictly
greater mass at one than at zero for the row of powers of two. -/
theorem powers_of_two {p : ℝ} (hp : p ∈ Set.Ioc (1/4) (1/2)) :
    ∃ n : ℕ, 0 < n ∧ atom p (binaryRow n) 0 < atom p (binaryRow n) (fun _ => 1) := by
  obtain ⟨n, hn, h⟩ := LazyWalk.lazy_shift_fails hp.1
  refine ⟨n, hn, ?_⟩
  rw [atom_zero]
  unfold atom
  convert! h using 3

/-- Exact cutoff for maximal mass at zero uniformly over finite rational matrices. -/
theorem threshold {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) :
    (∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ),
      atom p A b ≤ atom p A 0) ↔ p ≤ 1/4 := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨n, _, hn⟩ := powers_of_two (p := p) ⟨ht, hp.2⟩
    exact hn.not_ge (h (binaryRow n) (fun _ => 1))
  · intro h _ _ _ _ A b
    rw [atom_zero]
    exact LazyWalk.lazy_shift_quarter h A b

/-- At or below the cutoff, every nonzero target is strictly less likely than zero. -/
theorem strict_origin {I N : Type} [Fintype I] [Fintype N] {p : ℝ}
    (hp : 0 ≤ p) (hle : p ≤ 1/4) (A : Matrix N I ℚ) (b : N → ℚ) (hb : b ≠ 0) :
    atom p A b < atom p A 0 := by
  rw [atom_zero]
  exact LazyWalk.Exact.strict_shift hp hle A b hb

end FiniteMath.Review.Shift
