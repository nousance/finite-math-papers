module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

/-! # The cores of listed spaces and the count of distinct systems

The spaces of relations above half the leading fair mass are classified by a core and by
signed copies. This is Theorem B of the supplement with its table of cores, the support
bound, and the combined coefficients at deficiency two and three.
-/

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppCores

open Module Finset
open scoped Classical

/-- A space of relations between m coordinates. -/
abbrev Plane (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m d : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def Satisfies (H : Plane m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The probability that fair random signs satisfy every relation in H. -/
def mass (H : Plane m) : ℝ :=
  (univ.filter fun x : Fin m → Bool => Satisfies H fun i => sign (x i)).card / 2 ^ m

/-- The fair mass, normalized by the largest mass in this dimension. -/
def beta (H : Plane m) : ℝ := 2 ^ finrank ℝ H * mass H

/-- The spaces of dimension d above half the leading mass. -/
def listed (m d : ℕ) : Set (Plane m) := {H | finrank ℝ H = d ∧ 1/2 < beta H}

/-- Coordinates which occur in some relation. -/
def active (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

/-- Two coordinates agree up to a fixed sign on every solution. -/
def Same (H : Plane m) (i j : Fin m) : Prop := ∃ b, ∀ x, Satisfies H x → x i = sign b * x j

/-- The least index of each class of coordinates. -/
def reps (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∀ j, Same H i j → i ≤ j

/-- The class of i is absent from the remaining equations: it can be changed alone. -/
def Loose (H : Plane m) (i : Fin m) : Prop :=
  ∃ x, Satisfies H x ∧ x i ≠ 0 ∧ ∀ j, ¬ Same H i j → x j = 0

/-- The number K of classes, and the number s of classes in the core. -/
def classes (H : Plane m) : ℕ := (reps H).card
def used (H : Plane m) : ℕ := ((reps H).filter fun i => ¬ Loose H i).card

/-- A core has no two equivalent coordinates and uses all of them. -/
def Core (H : Plane m) : Prop := (∀ i, i ∈ active H) ∧ ∀ i j, Same H i j → i = j

/-- The rows of the table of cores: no equation, one circuit on 4, 6 or 8 labels,
two disjoint 4-circuits, two 4-circuits meeting at one index, and equal signed sums
on t + 3 pairs. -/
inductive Row
  | empty
  | circuit (h : Fin 3)
  | apart
  | meeting
  | pairs (t : ℕ)

namespace Row

/-- The columns r, s, β and U of the table. -/
def rank : Row → ℕ
  | empty => 0
  | circuit _ => 1
  | apart => 2
  | meeting => 2
  | pairs t => t + 2

def size : Row → ℕ
  | empty => 0
  | circuit h => 2 * (h.val + 2)
  | apart => 8
  | meeting => 7
  | pairs t => 2 * (t + 3)

def beta : Row → ℝ
  | empty => 1
  | circuit h => ((2 * (h.val + 2)).choose (h.val + 2) : ℝ) / 2 ^ (2 * (h.val + 2) - 1)
  | apart => 9 / 16
  | meeting => 9 / 16
  | pairs t => 1 / 2 + 1 / 2 ^ (t + 3)

def number : Row → ℕ
  | empty => 1
  | circuit h => 2 ^ (2 * (h.val + 2) - 1)
  | apart => 35 * 2 ^ 6
  | meeting => 70 * 2 ^ 6
  | pairs t => (2 * (t + 3)).factorial / (2 ^ (t + 3) * (t + 3).factorial) * 2 ^ (2 * (t + 3) - 1)

/-- The rows with at most d equations. -/
def upTo (d : ℕ) : Finset Row :=
  ({empty, circuit 0, circuit 1, circuit 2, apart, meeting} ∪ (range d).image pairs).filter
    fun R => R.rank ≤ d

end Row

/-- The signed sum of the coordinates in A. -/
def circuit (A : Finset (Fin m)) (b : Fin m → Bool) : Fin m → ℝ :=
  fun i => if i ∈ A then sign (b i) else 0

/-- The equations named in the first column of the table. The pairs are given by a
fixed-point-free involution f. -/
def Shape : (R : Row) → Plane R.size → Prop
  | .empty, H => H = ⊥
  | .circuit _, H => ∃ b, H = Submodule.span ℝ {circuit univ b}
  | .apart, H => ∃ A b, A.card = 4 ∧ H = Submodule.span ℝ {circuit A b, circuit Aᶜ b}
  | .meeting, H => ∃ A B b, A.card = 4 ∧ B.card = 4 ∧ (A ∩ B).card = 1 ∧
      H = Submodule.span ℝ {circuit A b, circuit B b}
  | .pairs t, H => ∃ (f : Fin (2 * (t + 3)) → Fin (2 * (t + 3))) (b : _ → Bool),
      (∀ i, f (f i) = i ∧ f i ≠ i) ∧
      H = Submodule.span ℝ (Set.range fun p : _ × _ =>
        circuit {p.1, f p.1} b - circuit {p.2, f p.2} b)

/-- The one-side count of Theorem B, with K = m - d + r classes. -/
def count (m d : ℕ) (R : Row) : ℕ :=
  Nat.stirlingSecond m (m - d + R.rank) * 2 ^ (d - R.rank) *
    (m - d + R.rank).choose R.size * R.number

/-- One side for a rectangle and two for a square. -/
def sides (m n : ℕ) : ℝ := if m = n then 2 else 1

/-- The table of cores: each row consists exactly of the named equations, there are U of
them on a given set of labels, and they have the stated normalized mass. -/
theorem table (R : Row) :
    {H : Plane R.size | Core H ∧ H ∈ listed R.size R.rank} = {H | Shape R H} ∧
    {H : Plane R.size | Shape R H}.ncard = R.number ∧
    ∀ H, Shape R H → beta H = R.beta := by
  sorry

/-- The table is complete, and its rows are told apart by r and s. -/
theorem complete {s : ℕ} (H : Plane s) (hc : Core H) (hb : 1/2 < beta H) :
    ∃! R : Row, R.size = s ∧ R.rank = finrank ℝ H := by
  sorry

/-- Every listed space has the numbers r and s of exactly one row, and its mass. -/
theorem rows (H : Plane m) (hH : H ∈ listed m d) :
    ∃ R : Row, R.rank ≤ d ∧ classes H + d = m + R.rank ∧ used H = R.size ∧
      beta H = R.beta ∧
      ∀ Q : Row, classes H + d = m + Q.rank → used H = Q.size → Q = R := by
  sorry

/-- Theorem B: the number of distinct spaces in a row. -/
theorem counts (hd : d ≤ m) (R : Row) (hr : R.rank ≤ d) :
    {H ∈ listed m d | classes H + d = m + R.rank ∧ used H = R.size}.ncard = count m d R := by
  sorry

/-- The rows summed in the next statement are those with at most d equations. -/
theorem mem_upTo (R : Row) : R ∈ Row.upTo d ↔ R.rank ≤ d := by
  sorry

/-- The main sum of Theorem A for fair signs, as a sum over the table. -/
theorem fair (hd : d ≤ m) (n : ℕ) :
    sides m n * ∑ᶠ H ∈ listed m d, mass H ^ n =
      ∑ R ∈ Row.upTo d, count m d R * (sides m n * (R.beta / 2 ^ d) ^ n) := by
  sorry

/-- The support bound of Theorem A. -/
theorem support (H : Plane m) (hH : H ∈ listed m d) :
    (active H).card ≤ used H + 2 * (m - classes H) ∧
      used H + 2 * (m - classes H) ≤ 2 * d + 6 := by
  sorry

/-- The bound is attained by one circuit on eight labels and d - 1 further copies. -/
theorem sharp (hd : 1 ≤ d) (hm : 2 * d + 6 ≤ m) :
    ∃ H ∈ listed m d, (active H).card = 2 * d + 6 ∧ used H = 8 ∧ classes H + d = m + 1 := by
  sorry

/-- The list in Theorem A is finite up to relabelling. There are finitely many planes which
use all their coordinates, and for every m each listed plane is one of them placed on some of
the m coordinates. -/
theorem types (d : ℕ) : ∃ L : Set (Σ s, Plane s), L.Finite ∧
    (∀ T ∈ L, T.1 ≤ 2 * d + 6 ∧ T.2 ∈ listed T.1 d ∧ ∀ i, i ∈ active T.2) ∧
    ∀ (m : ℕ) (H : Plane m), H ∈ listed m d → ∃ T ∈ L, ∃ e : Fin T.1 ↪ Fin m,
      ∀ x : Fin m → ℝ, Satisfies H x ↔ Satisfies T.2 (x ∘ e) := by
  sorry

/-- The five coefficients at deficiency two, for one side. -/
theorem two (hm : 2 ≤ m) :
    {H ∈ listed m 2 | beta H = 1}.ncard = 12 * m.choose 4 + 4 * m.choose 3 ∧
    {H ∈ listed m 2 | beta H = 3/4}.ncard = 240 * m.choose 6 + 160 * m.choose 5 ∧
    {H ∈ listed m 2 | beta H = 5/8}.ncard =
      1792 * m.choose 8 + 1344 * m.choose 7 + 480 * m.choose 6 ∧
    {H ∈ listed m 2 | beta H = 9/16}.ncard = 2240 * m.choose 8 + 4480 * m.choose 7 ∧
    {H ∈ listed m 2 | beta H = 35/64}.ncard = 11520 * m.choose 10 + 9216 * m.choose 9 ∧
    ∀ H ∈ listed m 2, beta H = 1 ∨ beta H = 3/4 ∨ beta H = 5/8 ∨ beta H = 9/16 ∨
      beta H = 35/64 := by
  sorry

/-- The combined coefficient of 9/16 at deficiency three, for one side. -/
theorem three (hm : 3 ≤ m) :
    {H ∈ listed m 3 | beta H = 9/16}.ncard =
      264320 * m.choose 8 + 483840 * m.choose 9 + 201600 * m.choose 10 := by
  sorry

end FiniteMath.Verification.ExpansionSuppCores
end
