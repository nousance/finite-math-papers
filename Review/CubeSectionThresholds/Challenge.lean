module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Thresholds for constraints of bounded width and for systems of tests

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

/-- Lemma 2.1: a test with at least two nonzero coefficients passes with probability at most `3/4`, and
the probability tends to zero with the number of nonzero coefficients: for every `α > 0` there is `w`
such that every test with more than `w` nonzero coefficients passes with probability less than `α`. -/
theorem width :
    (∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ), 2 ≤ #(univ.filter fun i => c i ≠ 0) →
      (passCount c₀ c : ℝ) ≤ 3/4 * 2^r) ∧
    ∀ α : ℝ, 0 < α → ∃ w : ℕ, ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ),
      w < #(univ.filter fun i => c i ≠ 0) → (passCount c₀ c : ℝ) < α * 2^r := by
  sorry

/-- Theorem 12.2: for every width `w` and threshold `0 < α ≤ 1` some `s ≥ 1` decides it. -/
theorem locality (w : ℕ) {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) : ∃ s, 1 ≤ s ∧ Local w α s := by
  sorry

/-- Theorem 12.3: if every test with more than `w` nonzero coefficients passes with probability
less than `α`, and `s ≥ 1` decides `α` for width `w`, then a system of tests on `k` variables has at
least `α 2^k` solutions exactly when each subsystem of at most `s` tests has. By `width` and `locality`
there are such `w` and `s` for every `α`. -/
theorem test_locality {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) {w : ℕ}
    (hw : ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ), w < #(univ.filter fun i => c i ≠ 0) →
      (passCount c₀ c : ℝ) < α * 2^r)
    {s : ℕ} (hs : 1 ≤ s) (hl : Local w α s) {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) :
    α * 2^k ≤ systemCount a b univ ↔ ∀ T : Finset (Fin m), #T ≤ s → α * 2^k ≤ systemCount a b T := by
  sorry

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

/-- The number of `x ∈ {0,1}^k` that pass every test `c_{j,0} + c_{j,1} x₁ + ⋯ + c_{j,k} x_k ∈
{0, c_{j,k+1}}` of the string. -/
def solutionCount {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : ℕ :=
  #(univ.filter fun x : Fin k → Bool => ∀ j,
    coeff z j 0 + ∑ i : Fin k, coeff z j (Fin.castSucc i).succ * (x i).toNat = 0 ∨
    coeff z j 0 + ∑ i : Fin k, coeff z j (Fin.castSucc i).succ * (x i).toNat = coeff z j (Fin.last (k+1)))

/-- Section 12.3: every test with real coefficients has the same solutions as a test with integer
coefficients and the values `0` and `e ≥ 1`, of the form that the strings encode. -/
theorem integer_tests {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) :
    ∃ (d₀ : ℤ) (d : Fin k → ℤ) (e : ℤ), 1 ≤ e ∧ ∀ x : Fin k → Bool,
      (c₀ + ∑ i, c i * (x i).toNat = 0 ∨ c₀ + ∑ i, c i * (x i).toNat = 1) ↔
      (d₀ + ∑ i, d i * (x i).toNat = 0 ∨ d₀ + ∑ i, d i * (x i).toNat = e) := by
  sorry

/-- Theorem 1.5, second item: for `0 < α ≤ 1` there are `h` and `e` such that for all `k, m, L ≥ 1`
a circuit of depth at most `h` and size at most `N^e`, with `N = m (k+2) L` input bits, accepts
exactly the strings that encode a system of `m` tests on `k` variables with at least `α 2^k`
solutions. -/
theorem circuits {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) : ∃ h e : ℕ, ∀ k m L : ℕ, 1 ≤ k → 1 ≤ m → 1 ≤ L →
    ∃ C : Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
      ∀ z, C.eval z = true ↔ Encodes z ∧ α * 2^k ≤ solutionCount z := by
  sorry

end FiniteMath.Verification.CubeSectionThresholds
