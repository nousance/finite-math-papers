module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Strict comparison and exact densities

Systems of tests `c₀ + c₁ x₁ + ⋯ + c_k x_k ∈ {0,1}` on binary inputs, and a threshold `0 < α ≤ 1`. A
subsystem of a size given explicitly in terms of `α` has the same comparison with `α` as the whole
system, with the outcomes `<`, `=` and `>`. So circuits of constant depth and polynomial size decide each
comparison. If the density is exactly `α`, an explicit number of inputs determines the solutions, and so
it is enough to search one dimension to find out whether `α` is a density of sections, or of independent
sets of graphs. The computability of these searches is in `CubeSectionSearch`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionStrict

open Finset
open scoped Classical

/-- `H = ⌊4 (α^(-2) - 1)⌋`. -/
def controls (α : ℝ) : ℕ := ⌊4 * (α⁻¹^2 - 1)⌋₊

/-- `T = 2^H`. -/
def settings (α : ℝ) : ℕ := 2^controls α

/-- The digit of `0 < α ≤ 1` at the place `e`, which has the value `2^(-e)`, in the binary expansion
that terminates for dyadic numbers. The units place is `0`. -/
def digit (α : ℝ) (e : ℕ) : ℕ := ⌊α * 2^e⌋₊ % 2

/-- `E`: the place of the `(T+1)`st one of `α`, or of the last one if there are fewer. This is the
largest place of a one with at most `T` ones before it. -/
def stop (α : ℝ) : ℕ :=
  sSup {e | digit α e = 1 ∧ #((range e).filter fun i => digit α i = 1) ≤ settings α}

/-- `J = E + T + 1`. -/
def cap (α : ℝ) : ℕ := stop α + settings α + 1

/-- The number of `x ∈ {0,1}^r` that pass the test `c₀ + c₁ x₁ + ⋯ + c_r x_r ∈ {0,1}`. -/
def passCount {r : ℕ} (c₀ : ℝ) (c : Fin r → ℝ) : ℕ :=
  #(univ.filter fun x : Fin r → Bool =>
    c₀ + ∑ i, c i * (x i).toNat = 0 ∨ c₀ + ∑ i, c i * (x i).toNat = 1)

/-- The assignment `x` passes the tests `b j + ∑ i, a j i * x i ∈ {0,1}` with `j ∈ S`. -/
def Passes {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) (S : Finset (Fin m)) (x : Fin k → Bool) :
    Prop :=
  ∀ j ∈ S, b j + ∑ i, a j i * (x i).toNat = 0 ∨ b j + ∑ i, a j i * (x i).toNat = 1

/-- The number of solutions in `{0,1}^k` of the tests with `j ∈ S`. The density is this number divided
by `2^k`. -/
def systemCount {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ) (S : Finset (Fin m)) : ℕ :=
  #(univ.filter (Passes a b S))

/-- Fresh inputs: a test with `m ≥ 2` nonzero coefficients on fresh inputs passes with probability at
most `2^(-m) C(m+1, ⌊(m+1)/2⌋) ≤ (1 + m/4)^(-1/2)`. The contribution of the other inputs, whose values
are given, is part of `c₀`. -/
theorem fresh_inputs {m : ℕ} (hm : 2 ≤ m) (c₀ : ℝ) (c : Fin m → ℝ) (hc : ∀ i, c i ≠ 0) :
    (passCount c₀ c : ℝ) / 2^m ≤ ((m+1).choose ((m+1)/2) : ℝ) / 2^m ∧
    ((m+1).choose ((m+1)/2) : ℝ) / 2^m ≤ (1 + (m:ℝ)/4)^(-(1/2) : ℝ) := by
  sorry

/-- Selected tests: if each of the tests `0, 1, …, m-1` has at least two inputs with a nonzero
coefficient that the tests before it do not have, and `h` inputs have a nonzero coefficient in some test,
then the joint probability is at most `(1 + h/4)^(-1/2)`. -/
theorem selected_tests {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ)
    (h : ∀ j, 2 ≤ #(univ.filter fun i => a j i ≠ 0 ∧ ∀ l < j, a l i = 0)) :
    (systemCount a b univ : ℝ) / 2^k ≤
      (1 + (#(univ.filter fun i => ∃ j, a j i ≠ 0) : ℝ)/4)^(-(1/2) : ℝ) := by
  sorry

/-- Carries: in a sum of at most `T` inverse powers of two, deleting the terms with an exponent greater
than `E + T` does not change the digits through the place `E`, for every `E`. -/
theorem carries (T E : ℕ) (l : List ℕ) (hl : l.length ≤ T) :
    ⌊(l.map fun e => (1/2 : ℝ)^e).sum * 2^E⌋₊ =
      ⌊((l.filter fun e => e ≤ E + T).map fun e => (1/2 : ℝ)^e).sum * 2^E⌋₊ := by
  sorry

/-- Theorem C.1, first item: some subsystem of at most `T J` tests has a density with the same comparison
with `α` as the density of the system. -/
theorem same_comparison {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) {k m : ℕ} (a : Fin m → Fin k → ℝ)
    (b : Fin m → ℝ) : ∃ S : Finset (Fin m), #S ≤ settings α * cap α ∧
      ((systemCount a b S : ℝ) / 2^k < α ↔ (systemCount a b univ : ℝ) / 2^k < α) ∧
      ((systemCount a b S : ℝ) / 2^k = α ↔ (systemCount a b univ : ℝ) / 2^k = α) ∧
      (α < (systemCount a b S : ℝ) / 2^k ↔ α < (systemCount a b univ : ℝ) / 2^k) := by
  sorry

/-- Theorem C.1, third item, first sentence: if the density is `α`, a set `W` of at most `H + T (J-1)`
inputs determines the solutions. -/
theorem few_inputs {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) {k m : ℕ} (a : Fin m → Fin k → ℝ) (b : Fin m → ℝ)
    (h : (systemCount a b univ : ℝ) / 2^k = α) :
    ∃ W : Finset (Fin k), #W ≤ controls α + settings α * (cap α - 1) ∧
      ∀ x y : Fin k → Bool, (∀ i ∈ W, x i = y i) → (Passes a b univ x ↔ Passes a b univ y) := by
  sorry

/-- `S_k`: sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- `Γ(k)`: numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- `𝒮`: the densities `a / 2^k` with `k ≥ 1` and `a ∈ S_k`, together with zero. -/
def sectionDensities : Set ℝ :=
  {y | ∃ k, 1 ≤ k ∧ ∃ a ∈ linearSizes k, y = a / 2^k} ∪ {0}

/-- `𝒢`: the independence densities `a / 2^k` of graphs on `k` vertices, `a ∈ Γ(k)`. -/
def graphDensities : Set ℝ :=
  {y | ∃ k, ∃ a ∈ graphs k, y = a / 2^k}

/-- Theorem C.1, third item, the bound on the dimension: with `N = H + T (J-1) ≥ 1`, the number `α` is a
density of sections, or of graphs, exactly if it is one in dimension `N`, or on `N` vertices. -/
theorem one_dimension {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) :
    1 ≤ controls α + settings α * (cap α - 1) ∧
    (α ∈ sectionDensities ↔ ∃ a ∈ linearSizes (controls α + settings α * (cap α - 1)),
      α = a / 2^(controls α + settings α * (cap α - 1))) ∧
    (α ∈ graphDensities ↔ ∃ a ∈ graphs (controls α + settings α * (cap α - 1)),
      α = a / 2^(controls α + settings α * (cap α - 1))) := by
  sorry

/-- For rational `α = a/b` the place `E` is at most `(T+1) ⌈log₂ (b+1)⌉`. -/
theorem stop_rational {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    stop ((a:ℝ)/b) ≤ (settings ((a:ℝ)/b) + 1) * Nat.clog 2 (b+1) := by
  sorry

/-- For dyadic `α ≥ α₀ > 0` with the last one at the place `e` the bound on the number of inputs is
`O(1 + e)`, with a constant that depends only on `α₀`. -/
theorem dyadic_bound {α₀ : ℝ} (h₀ : 0 < α₀) : ∃ C : ℕ, ∀ α : ℝ, α₀ ≤ α → α ≤ 1 →
    ∀ e : ℕ, digit α e = 1 → (∃ n : ℕ, α * 2^e = n) →
      controls α + settings α * (cap α - 1) ≤ C * (1 + e) := by
  sorry

/-- The stars: the tests `x + y_i ∈ {0,1}` for `1 ≤ i ≤ n`, where `x` is the input `0` and `y_i` the
input `i`, have the density `1/2 + 2^(-n-1)`. If `n ≥ 1`, a set of inputs that determines the solutions
contains all of them. -/
theorem stars (n : ℕ) :
    let a : Fin n → Fin (n+1) → ℝ := fun j i => if i = 0 ∨ i = j.succ then 1 else 0
    (systemCount a 0 univ : ℝ) / 2^(n+1) = 1/2 + (1/2)^(n+1) ∧
    (1 ≤ n → ∀ W : Finset (Fin (n+1)),
      (∀ x y : Fin (n+1) → Bool, (∀ i ∈ W, x i = y i) → (Passes a 0 univ x ↔ Passes a 0 univ y)) →
      W = univ) := by
  sorry

/-- The clauses `z ∨ x_1`, `z ∨ ¬x_i ∨ x_(i+1)` for `1 ≤ i < n`, and `z ∨ ¬x_n`, with the numbers `0`,
`i` and `n`. The variable `z` is `v 0`, and `x_i` is `v i`. -/
def chainClause (n : ℕ) (j : Fin (n+1)) (v : Fin (n+1) → Bool) : Prop :=
  v 0 = true ∨ ((j : ℕ) ≠ 0 ∧ v j = false) ∨ ∃ h : (j : ℕ) + 1 < n + 1, v ⟨j + 1, h⟩ = true

/-- Why the shape of a test matters: for `n ≥ 1` the formula of these `n + 1` clauses of width at most
three has density `1/2`, and every proper subformula has a larger density. -/
theorem chain (n : ℕ) (hn : 1 ≤ n) :
    (#(univ.filter fun v : Fin (n+1) → Bool => ∀ j, chainClause n j v) : ℝ) / 2^(n+1) = 1/2 ∧
    ∀ S : Finset (Fin (n+1)), S ≠ univ →
      1/2 < (#(univ.filter fun v : Fin (n+1) → Bool => ∀ j ∈ S, chainClause n j v) : ℝ) / 2^(n+1) := by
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

/-- Theorem C.1, second item, for every real `0 < α ≤ 1`: there are `h` and `e` such that for all
`k, m, L ≥ 1` circuits of depth at most `h` and size at most `N^e`, with `N = m (k+2) L` input bits,
accept exactly the strings that encode a system of `m` tests on `k` variables with density `< α`, `= α`
and `> α`. -/
theorem comparison_circuits {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) :
    ∃ h e : ℕ, ∀ k m L : ℕ, 1 ≤ k → 1 ≤ m → 1 ≤ L →
      (∃ C : Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
        ∀ z, C.eval z = true ↔ Encodes z ∧ (solutionCount z : ℝ) / 2^k < α) ∧
      (∃ C : Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
        ∀ z, C.eval z = true ↔ Encodes z ∧ (solutionCount z : ℝ) / 2^k = α) ∧
      ∃ C : Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
        ∀ z, C.eval z = true ↔ Encodes z ∧ α < (solutionCount z : ℝ) / 2^k := by
  sorry

end FiniteMath.Verification.CubeSectionStrict
