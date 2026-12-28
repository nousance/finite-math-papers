module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Definitions of the statements on thresholds (the text of `CubeSectionThresholds/Challenge.lean`)

The definitions of the statement file, with the same names and text, so that the proof modules and
`Solution.lean` can import them, except `solutionCount`. That definition contains proofs (`by omega`),
whose bodies a module that imports it does not see, so `Solution.lean` repeats it, and the proof
modules use the copy `Thr.solCount`. The statement file's header follows.

## Thresholds for constraints of bounded width and for systems of tests

A constraint on a finite set `Ω` of variables is a set `Y` of variables with a set of allowed
assignments of `Y`. Whether a finite set of constraints of width at most `w` holds with probability
at least `α` is decided by its subsets of a size that depends only on `w` and `α`. The same holds
for systems of tests `c₀ + c₁ x₁ + ⋯ + c_k x_k ∈ {0,1}`, and for tests with integer coefficients
written in binary the question is decided by circuits of constant depth and polynomial size. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds

open Finset
open scoped Classical

/-- A constraint on the variables `Ω`: a set `vars` of variables and the allowed assignments of
`vars`. Its width is the number of its variables. -/
structure Constraint (Ω : Type) where
  vars : Finset Ω
  allowed : Set (vars → Bool)

/-- The constraint holds at `x` if the restriction of `x` to its variables is allowed. -/
def Constraint.Holds {Ω : Type} (c : Constraint Ω) (x : Ω → Bool) : Prop :=
  (fun v : c.vars => x v) ∈ c.allowed

/-- `Pr(I)`: the proportion of the assignments of `Ω` at which all constraints of `I` hold. -/
def prob {Ω : Type} [Fintype Ω] (I : Finset (Constraint Ω)) : ℝ :=
  (#(univ.filter fun x : Ω → Bool => ∀ c ∈ I, c.Holds x) : ℝ) / 2 ^ Fintype.card Ω

/-- `s` decides the threshold `α` for width `w`: on every finite set of variables, a finite set `I`
of constraints of width at most `w` has `Pr(I) ≥ α` exactly when every `J ⊆ I` with at most `s`
elements has `Pr(J) ≥ α`. -/
def Local (w : ℕ) (α : ℝ) (s : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (I : Finset (Constraint Ω)), (∀ c ∈ I, #c.vars ≤ w) →
    (α ≤ prob I ↔ ∀ J ⊆ I, #J ≤ s → α ≤ prob J)

/-- The number of `x ∈ {0,1}^r` that pass the test `c₀ + c₁ x₁ + ⋯ + c_r x_r ∈ {0,1}`. -/
def passCount {r : ℕ} (c₀ : ℝ) (c : Fin r → ℝ) : ℕ :=
  #(univ.filter fun x : Fin r → Bool =>
    c₀ + ∑ i, c i * (x i).toNat = 0 ∨ c₀ + ∑ i, c i * (x i).toNat = 1)

/-- The number of solutions in `{0,1}^k` of the tests `b j + ∑ i, a j i * x i ∈ {0,1}` with `j ∈ T`,
for a system of `m` tests on `k` variables. -/
def systemCount {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) (T : Finset (Fin m)) : ℕ :=
  #(univ.filter fun x : Fin k → Bool => ∀ j ∈ T,
    b j + ∑ i, a j i * (x i).toNat = 0 ∨ b j + ∑ i, a j i * (x i).toNat = 1)

/-- Circuits with inputs `ι`, as trees: gates for NOT, and for AND and OR of any number of
arguments. A gate used twice appears twice, so the size below is at least that of the circuit with
shared gates. -/
inductive Circuit (ι : Type) where
  | input : ι → Circuit ι
  | not : Circuit ι → Circuit ι
  | and : (n : ℕ) → (Fin n → Circuit ι) → Circuit ι
  | or : (n : ℕ) → (Fin n → Circuit ι) → Circuit ι

/-- The value of a circuit on the input bits `z`. -/
def Circuit.eval {ι : Type} : Circuit ι → (ι → Bool) → Bool
  | .input i, z => z i
  | .not c, z => !(c.eval z)
  | .and _ f, z => decide (∀ i, (f i).eval z = true)
  | .or _ f, z => decide (∃ i, (f i).eval z = true)

/-- The size of a circuit: the number of its gates. -/
def Circuit.size {ι : Type} : Circuit ι → ℕ
  | .input _ => 0
  | .not c => c.size + 1
  | .and _ f => (∑ i, (f i).size) + 1
  | .or _ f => (∑ i, (f i).size) + 1

/-- The depth of a circuit: the largest number of gates on a path from an input bit, or from a gate
without arguments, to the output. -/
def Circuit.depth {ι : Type} : Circuit ι → ℕ
  | .input _ => 0
  | .not c => c.depth + 1
  | .and _ f => (univ.sup fun i => (f i).depth) + 1
  | .or _ f => (univ.sup fun i => (f i).depth) + 1

/-- The integer with the binary digits `d 0, …, d (L-1)` in two's complement with `L` digits: digit
`i` has the weight `2^i`, except the last one, which has the weight `-2^(L-1)`. -/
def twos {L : ℕ} (d : Fin L → Bool) : ℤ :=
  ∑ i : Fin L, if d i then (if (i : ℕ) + 1 = L then -2 ^ (i : ℕ) else 2 ^ (i : ℕ)) else 0

/-- The integer `c_{j,l}` of a string of `m (k+2) L` bits: record `j` holds `c_{j,0}, …, c_{j,k+1}`
in this order, each with `L` digits, so digit `i` of `c_{j,l}` is the bit at the position
`((k+2) j + l) L + i`. -/
def coeff {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (l : Fin (k+2)) : ℤ :=
  twos fun i : Fin L => z (finProdFinEquiv (finProdFinEquiv (j, l), i))

/-- The string encodes a system: every `c_{j,k+1}` is nonzero. -/
def Encodes {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : Prop :=
  ∀ j, coeff z j (Fin.last (k+1)) ≠ 0

end FiniteMath.Verification.CubeSectionThresholds
