module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

@[expose] public section

/-! # The definitions of the statement file `ExpansionTermsCounts` -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsCounts

open Finset Module
open scoped Classical

variable {m n k : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The sum of the signs on `A`. -/
def form (A : Finset (Fin m)) (x : Fin m → Bool) : ℝ := ∑ i ∈ A, sign (x i)

/-- The probability that fair signs make both sums a sign. -/
def joint (A B : Finset (Fin m)) : ℝ :=
  (univ.filter fun x : Fin m → Bool => (form A x = 1 ∨ form A x = -1) ∧
    (form B x = 1 ∨ form B x = -1)).card / 2 ^ m

/-- `D_l(s) = 2^(-l) binom(l, (l+s)/2)`, and zero when the binomial is invalid. -/
def D (l : ℕ) (s : ℤ) : ℝ :=
  if Even (l + s) ∧ 0 ≤ l + s then (l.choose ((l + s) / 2).toNat : ℝ) / 2 ^ l else 0

def T (l : ℕ) (s : ℤ) : ℝ := D l (1 - s) + D l (-1 - s)

/-- The rows of the table of two forms. Entry `h` is for overlap `h`. -/
def entries : ℕ → ℕ → List ℝ
  | 3, 3 => [9/16, 9/16, 5/8]
  | 3, 5 => [15/32, 15/32, 1/2, 9/16]
  | 5, 5 => [25/64, 25/64, 13/32, 7/16, 1/2]
  | _, _ => []

/-- A space of relations between `m` labels. -/
abbrev Relations (m : ℕ) := Submodule ℝ (Fin m → ℝ)

def Satisfies (H : Relations m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The fair mass `h(H)`. -/
def mass (H : Relations m) : ℝ :=
  (univ.filter fun x : Fin m → Bool => Satisfies H fun i => sign (x i)).card / 2 ^ m

def beta (H : Relations m) : ℝ := 2 ^ finrank ℝ H * mass H

/-- The relation spaces of dimension `k` above the cutoff. -/
def listed (m k : ℕ) : Set (Relations m) := {H | finrank ℝ H = k ∧ 23/40 < beta H}

/-- Two labels are copies: every solution has equal values there, or every solution opposite ones. -/
def Same (H : Relations m) (i j : Fin m) : Prop :=
  ∃ b, ∀ x, Satisfies H x → x i = sign b * x j

/-- The least label of each class of copies. -/
def reps (H : Relations m) : Finset (Fin m) := univ.filter fun i => ∀ j, Same H i j → i ≤ j

/-- No remaining equation involves the class of `i`: some solution is nonzero exactly there. -/
def Loose (H : Relations m) (i : Fin m) : Prop :=
  ∃ x, Satisfies H x ∧ x i ≠ 0 ∧ ∀ j, ¬ Same H i j → x j = 0

/-- The number `b` of classes, and the number `s` of classes which the remaining equations use. -/
def classes (H : Relations m) : ℕ := (reps H).card
def used (H : Relations m) : ℕ := ((reps H).filter fun i => ¬ Loose H i).card

/-- A core uses all of its labels and has no copies. -/
def Core (H : Relations m) : Prop := (∀ i, ∃ u ∈ H, u i ≠ 0) ∧ ∀ i j, Same H i j → i = j

/-- The rows of the table of cores: copies only, one four-term sum, one six-term sum, and three
equal pair sums. -/
inductive Row
  | copies
  | four
  | six
  | pairs

namespace Row

/-- The columns `r`, `s`, `β` and `U`. -/
def r : Row → ℕ
  | copies => 0
  | four => 1
  | six => 1
  | pairs => 2

def s : Row → ℕ
  | copies => 0
  | four => 4
  | six => 6
  | pairs => 6

def beta : Row → ℝ
  | copies => 1
  | four => 3/4
  | six => 5/8
  | pairs => 5/8

def U : Row → ℕ
  | copies => 1
  | four => 8
  | six => 32
  | pairs => 480

end Row

/-- The relations named in the first column. The last space consists of the vectors
`(u+v, u+v, -u, -u, -v, -v)`, up to a permutation and changes of sign. -/
def Shape : (R : Row) → Relations R.s → Prop
  | .copies, H => H = ⊥
  | .four, H => ∃ b : Fin 4 → Bool, H = Submodule.span ℝ {fun i => sign (b i)}
  | .six, H => ∃ b : Fin 6 → Bool, H = Submodule.span ℝ {fun i => sign (b i)}
  | .pairs, H => ∃ (σ : Equiv.Perm (Fin 6)) (b : Fin 6 → Bool), ∀ w : Fin 6 → ℝ,
      w ∈ H ↔ ∃ u v : ℝ, ∀ i, w (σ i) = sign (b i) * ![u + v, u + v, -u, -u, -v, -v] i

/-- `N_j(n) = S(n, n - j)`, and zero for `j > n`. -/
def N (j n : ℕ) : ℕ := if j ≤ n then Nat.stirlingSecond n (n - j) else 0

/-- The polynomials of Theorem 1. -/
def F (k n : ℕ) : ℕ := 2 ^ (k + 1) * N k n
def G (k n : ℕ) : ℕ := 2 ^ (k + 3) * N (k - 1) n * (n - k + 1).choose 4
def H (k n : ℕ) : ℕ :=
  2 ^ (k + 5) * N (k - 1) n * (n - k + 1).choose 6 +
    15 * 2 ^ (k + 4) * N (k - 2) n * (n - k + 2).choose 6

end FiniteMath.Verification.ExpansionTermsCounts
end
