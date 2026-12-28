module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Module Finset Topology
open scoped Classical

namespace CorrectionLists

/-- V is the allowed space, the orthogonal complement of the relation
space. Thus the defect is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ}

def signs (x : Fin m → Bool) : Fin m → ℝ :=
  fun i => if x i then 1 else -1

def ternary (y : Fin m → Fin 3) : Fin m → ℝ :=
  fun i => ![(0:ℝ),1,-1] (y i)

/-- Each subspace spanned by a subset of a grid occurs once. -/
def spans {α : Type} [Fintype α] (grid : α → Fin m → ℝ) : Finset (Space m) :=
  univ.powerset.image fun S : Finset α => Submodule.span ℝ (grid '' (S : Set α))

def signSpan (V : Space m) : Space m :=
  Submodule.span ℝ (signs '' {x | signs x ∈ V})

def fair (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun x => signs x ∈ V).card : ℝ) / 2^m

def cutoff (d : ℕ) : ℝ := (1/2:ℝ)^(d+1)

def c (j : ℕ) : ℝ := if j = 0 then 2 else 1

def strict (m d : ℕ) : Finset (Space m) :=
  (spans signs).filter fun V => finrank ℝ V + d = m ∧ cutoff d < fair V

def boundary (m d : ℕ) : Finset (Space m) :=
  (spans signs).filter fun V => finrank ℝ V + d = m ∧ fair V = cutoff d

/-- One representative per block, with all other coordinates equal to
that representative up to their chosen signs. -/
def Signed (W : Space m) (block : Fin m → Fin k)
    (rep : Fin k → Fin m) (o : Fin m → Bool) : Prop :=
  (∀ j, block (rep j) = j) ∧ (∀ j, o (rep j) = true) ∧
    ∀ x, x ∈ W ↔ ∀ i, x i = signs o i * x (rep (block i))

def copies (m d : ℕ) : Finset (Space m) :=
  (spans signs).filter fun W =>
    ∃ k : ℕ, k + (d+1) = m ∧ ∃ block rep o, Signed (k := k) W block rep o

/-- Immediate extensions in allowed-space coordinates are predecessors
in relation-space coordinates. Count the sign-spanned ones at each W. -/
def r (W : Space m) : ℕ :=
  ((spans signs).filter fun V => W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1).card

/-- The extra predecessors are spanned on the ternary grid and fail to
be spanned by their signs. Keep this grid even for zero-free laws. -/
def extra (W : Space m) : Finset (Space m) :=
  (spans ternary).filter fun V =>
    W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 ∧ signSpan V ≠ V

def blockSize (block : Fin m → Fin k) (j : Fin k) : ℕ :=
  (univ.filter fun i => block i = j).card

/-- Entry masses in the order 0, +1, −1. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if ternary y ∈ V then ∏ i, entry ρ δ (y i) else 0

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ternary (x j) i
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- The strict terms are removed from both probabilities. -/
def tail (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  let m := n-j
  rankProbability m n ρ δ (fun t => t+d ≤ m) -
    c j * ∑ V ∈ strict m d, mass ρ δ V ^ n

def point (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  let m := n-j
  rankProbability m n ρ δ (fun t => t+d = m) -
    c j * ∑ V ∈ strict m d, mass ρ δ V ^ n

/-- All four sums retain the original signs. The opposite copies at
gap one have only m trials. The tail uses e = 1 and the point e = 0. -/
def correction (d j n : ℕ) (ρ δ e : ℝ) : ℝ :=
  let m := n-j
  c j * (∑ V ∈ boundary m d, mass ρ δ V ^ n) +
  (if j = 1 then ∑ W ∈ copies n d, mass ρ δ W ^ m else 0) +
  c j * (∑ W ∈ copies m d, (e - r W) * mass ρ δ W ^ n) +
  c j * (∑ W ∈ copies m d, ∑ V ∈ extra W, (mass ρ δ V ^ n - mass ρ δ W ^ n))

/-- A partition is encoded by the map to the least element of each block. -/
def weightedStirling (m k : ℕ) : ℕ :=
  ∑ P ∈ (univ : Finset (Fin m → Fin m)).filter (fun P =>
    (∀ i, P i ≤ i) ∧ (∀ i, P (P i) = P i) ∧ (univ.image P).card = k),
    ∏ i ∈ univ.image P, (2 ^ blockSize P i - 1)

def signedCopies (t m : ℕ) : ℕ :=
  if t ≤ m then 2^t * Nat.stirlingSecond m (m-t) else 0

def incidences (d m : ℕ) : ℕ :=
  if d+1 ≤ m then
    2^d * (weightedStirling m (m-(d+1)) - Nat.stirlingSecond m (m-(d+1)))
  else 0

/-- Each row specifies core defect, active labels and signed count. -/
def lifts (m d : ℕ) : ℕ :=
  let rows : List (ℕ × ℕ × ℕ) :=
    [(1,5,80), (2,6,1440), (3,7,13440), (4,8,26880), (2,8,26880), (3,8,161280)]
  (rows.map fun (a, s, u) =>
    if a ≤ d then 2^(d-a) * Nat.stirlingSecond m (m-d+a) *
      ((m-d+a).choose s * u) else 0).sum

def coefficient (d j m : ℕ) (e : ℝ) : ℝ :=
  c j * ((lifts m d : ℝ) - incidences d m + e * signedCopies (d+1) m) +
    if j = 1 then (2:ℝ)^(d+1) * signedCopies (d+1) (m+1) else 0

def exponent (d : ℕ) : ℕ := if d = 1 then 5 else 2*d+4

def leading (d j : ℕ) : ℝ := 2 * c j / (3 * ((d-2).factorial:ℝ))

end CorrectionLists

open CorrectionLists

/-- Numbers of the two kinds of quotient directions, including singleton blocks. -/
theorem correction_direction_counts :
    ∀ (m k : ℕ) (W : Space m) (block : Fin m → Fin k) (rep : Fin k → Fin m)
      (o : Fin m → Bool), Signed W block rep o →
      let D := ∏ i, (2 ^ blockSize block i - 1)
      let J := ∏ i, (3 ^ blockSize block i - 2 ^ blockSize block i)
      2 * r W + 1 = D ∧ 2 * (extra W).card + 2 * D = J + 1 := by
  sorry

/-- Corollary 13 with a single strict exponential rate for the two probabilities. -/
theorem correction_at_cutoff :
    ∀ d j : ℕ, 0 < d → 2 ≤ d+j → ∀ T : ℝ,
      ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
        ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n:ℝ)*δ^2 ≤ T →
          |tail d j n ρ δ - correction d j n ρ δ 1| ≤ θ^n ∧
          |point d j n ρ δ - correction d j n ρ δ 0| ≤ θ^n := by
  sorry

/-- At fair signs the coefficient is a polynomial in the number of rows,
with the same degree and leading coefficient for both probabilities. -/
theorem correction_fair_polynomial :
    ∀ d j : ℕ, 0 < d → 2 ≤ d+j →
      (∀ e : ℝ, ∃ P : Polynomial ℝ,
        (∀ m : ℕ, P.eval (m:ℝ) = coefficient d j m e) ∧
        P.natDegree = exponent d ∧ P.leadingCoeff = leading d j) ∧
      ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
        |tail d j n 0 0 - cutoff d ^ n * coefficient d j (n-j) 1| ≤ θ^n ∧
        |point d j n 0 0 - cutoff d ^ n * coefficient d j (n-j) 0| ≤ θ^n := by
  sorry

/-- Normalized errors after subtracting every term strictly above the cutoff. -/
theorem correction_leading_limit :
    ∀ d j : ℕ, 0 < d → 2 ≤ d+j →
      Tendsto (fun n : ℕ => tail d j n 0 0 / ((n:ℝ)^exponent d * cutoff d^n))
        atTop (𝓝 (leading d j)) ∧
      Tendsto (fun n : ℕ => point d j n 0 0 / ((n:ℝ)^exponent d * cutoff d^n))
        atTop (𝓝 (leading d j)) := by
  sorry

end FiniteMath.Boundary.Verification
end
