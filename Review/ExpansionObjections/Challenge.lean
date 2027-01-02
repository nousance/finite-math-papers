module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Intermediate claims about folds and sign vectors

The first part concerns (22) of Blinovsky, arXiv:1511.05283v7. The second concerns (2.18)
and the identification of events in (3.13) of Irmatov, arXiv:2405.05082v1. These examples
do not contradict either paper's proposed main asymptotic. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionObjections

open Filter Finset
open scoped Classical

abbrev Signs (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def sign (a : Signs n) : Fin n → ℝ := fun i => if a i then 1 else -1

/-! ## Folding a normal vector -/

/-- `P((a,v) = 0)` for a uniform `a ∈ {-1,1}^n`. -/
def atom (v : Fin n → ℝ) : ℝ :=
  ((univ.filter fun a : Signs n => ∑ i, sign a i * v i = 0).card : ℝ) / 2^n

/-- The vector of display (21) before it is normalized, which does not change the event
`(a,v) = 0`. The first `r-1` coordinates are kept, the tail with signs `b` is added to coordinate
`r`, and the tail is set to zero. The signs of `b` at the first `r` places play no role. This takes
the last retained nonzero coordinate as the place of the fold, which is `r` for a vector of full
support. The display before (24) has this index, while (21) prints `n-q` for it. -/
def fold (r : ℕ) (b : Signs n) (v : Fin n → ℝ) : Fin n → ℝ := fun i =>
  if i.val + 1 < r then v i
  else if i.val + 1 = r then v i + ∑ j with r ≤ j.val, sign b j * v j
  else 0

/-- The signs of `c` relative to its coordinate `r`: equal to `+` where `c` agrees with it. -/
def relative (r : ℕ) (c : Signs n) : Signs n := fun j => decide (∀ i : Fin n, i.val + 1 = r → c j = c i)

/-- The original atom is the average of the folded atoms. -/
theorem fold_average (r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) (v : Fin n → ℝ) :
    atom v = (∑ b : Signs n, atom (fold r b v)) / 2^n := by
  sorry

/-- If `c` is orthogonal to `v`, fold with the tail signs of `c` relative to its coordinate `r`. Then the first `r` signs of `c`, and their negatives, solve the folded equation. -/
theorem fold_prefix (r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) (v : Fin n → ℝ) (c : Signs n)
    (hc : ∑ i, sign c i * v i = 0) :
    (1/2)^(r-1) ≤ atom (fold r (relative r c) v) := by
  sorry

/-- What holds for `n-1` sampled rows `x`: up to a factor they have a single normal, and the unit
normal `v` has full support and atom at most `0.55^n`. For `r = ⌊0.7n⌋` the tail signs of each
sampled row give a folded atom that is larger than the original one. -/
def Obstructed (n : ℕ) (x : Fin (n-1) → Signs n) : Prop :=
  ∃ v : Fin n → ℝ, ∑ i, v i ^ 2 = 1 ∧ (∀ i, v i ≠ 0) ∧
    (∀ u : Fin n → ℝ, (∀ k, ∑ i, sign (x k) i * u i = 0) ↔ ∃ t : ℝ, u = t • v) ∧
    0 < atom v ∧ atom v ≤ 0.55^n ∧ atom v < (1/2)^(7*n/10-1) ∧
    ∀ k, (1/2)^(7*n/10-1) ≤ atom (fold (7*n/10) (relative (7*n/10) (x k)) v)

/-- With probability tending to one, at an exponential rate, the sampled rows are of this kind. -/
theorem fold_obstruction :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ n : ℕ in atTop,
      1 - κ^n ≤ ((univ.filter (Obstructed n)).card : ℝ) / 2^((n-1)*n) := by
  sorry

/-- For every large `n` there are a singular sign matrix and a normal `v` in the range of display
(22), that is of full support and with atom at most `0.51^(n/2)`, for which the first inequality
`P((a, v̄_b) = 0) ≤ P((a, v) = 0)` fails for some `b`. -/
theorem first_inequality_fails :
    ∀ᶠ n : ℕ in atTop, ∃ (A : Fin n → Signs n) (v : Fin n → ℝ),
      ∑ i, v i ^ 2 = 1 ∧ (∀ i, v i ≠ 0) ∧
      (∀ u : Fin n → ℝ, (∀ k, ∑ i, sign (A k) i * u i = 0) ↔ ∃ t : ℝ, u = t • v) ∧
      atom v ≤ (0.51:ℝ)^((n:ℝ)/2) ∧ ∃ b, atom v < atom (fold (7*n/10) b v) := by
  sorry

/-- A small illustration, outside that range: the normal `(1,1,1,1)/2` with `r = 2`. -/
theorem fold_four :
    atom (fun _ : Fin 4 => (1/2:ℝ)) = 3/8 ∧
      atom (fold 2 ![true, true, true, false] (fun _ : Fin 4 => (1/2:ℝ))) = 1/2 := by
  sorry

/-! ## Three rows with an extra sign vector in their span -/

/-- The vertex `(1, b_1, …, b_n)`, as in display (2.9). -/
def point (b : Signs n) : Fin (n+1) → ℝ := Fin.cons 1 (sign b)

/-- The set counted in display (2.18): `n` linearly independent vertices, in order, whose span
contains a sign vector other than these vertices and their negatives. -/
def extra (n : ℕ) : Finset (Fin n → Signs n) :=
  univ.filter fun w => LinearIndependent ℝ (fun i => point (w i)) ∧
    ∃ z : Fin (n+1) → ℝ, (∀ j, z j = 1 ∨ z j = -1) ∧
      z ∈ Submodule.span ℝ (Set.range fun i => point (w i)) ∧
      ∀ i, z ≠ point (w i) ∧ z ≠ -point (w i)

/-- For three independent uniform vertices, `v₁ + v₂ - v₃` is a sign vector with probability
`(3/4)^n`. Among these triples a share of at most `2(2/3)^n` is dependent. -/
theorem three_vertices (n : ℕ) :
    let S := univ.filter fun w : Fin 3 → Signs n =>
      ∀ j, (point (w 0) + point (w 1) - point (w 2)) j = 1 ∨
        (point (w 0) + point (w 1) - point (w 2)) j = -1
    (S.card : ℝ) / 2^(3*n) = (3/4)^n ∧
      ((S.filter fun w => ¬ LinearIndependent ℝ fun i => point (w i)).card : ℝ) / S.card ≤
        2 * (2/3)^n := by
  sorry

/-- The lower bound for the left side of (2.18). -/
theorem extra_lower (n : ℕ) (hn : 3 ≤ n) :
    (3/4)^n * (1 - 2*(2/3)^n) / 2 ≤ ((extra n).card : ℝ) / 2^(n^2) := by
  sorry

/-- It exceeds the bound `n²/2^(n-1)` stated in (2.18) for every `n ≥ 18`. -/
theorem extra_exceeds (n : ℕ) (hn : 18 ≤ n) :
    (n:ℝ)^2 / 2^(n-1) < ((extra n).card : ℝ) / 2^(n^2) := by
  sorry

/-- Four independent normalized rows with an extra sign vector. Every real combination
giving signs has a zero coefficient on the second or fourth row. This separates the
two events identified in (3.13) of Irmatov, arXiv:2405.05082v1. -/
theorem strict_support :
    let w : Fin 4 → Signs 4 := ![![true, true, true, true], ![true, false, false, false],
      ![true, true, true, false], ![false, true, false, true]]
    w ∈ extra 4 ∧ ∀ c : Fin 4 → ℝ,
      (∀ j, (∑ i, c i * point (w i) j) = 1 ∨ (∑ i, c i * point (w i) j) = -1) →
        c 1 = 0 ∨ c 3 = 0 := by
  sorry

end FiniteMath.Verification.ExpansionObjections
end
