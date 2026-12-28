module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The labelled count in closed form, and the largest product for every deletion length

Reduced sign matrices of rank `h + 1`, with more columns than the rank and at least as many
rows as columns. Labels are retained: signs and permutations give different matrices when
they change an entry. The definitions are those of the comparisons `ProductCounts` and
`ProductDeletion`. -/

noncomputable section
namespace FiniteMath.Verification.ProductFurther

variable {I J : Type} [Fintype I] [Fintype J]

def Distinct (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def Admissible (M : Matrix I J ℝ) (h : ℕ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧ Distinct M.row ∧ Distinct M.col ∧
  M.rank = h+1 ∧ h+1 < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I

open scoped Classical in
/-- The matrix without the rows in `E`. -/
def remaining (M : Matrix I J ℝ) (E : Finset I) :=
  M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id

/-! ## The labelled count -/

def Drops (M : Matrix I J ℝ) (E : Finset I) := (remaining M E).rank < M.rank

def Minimal (M : Matrix I J ℝ) (E : Finset I) : Prop :=
  Drops M E ∧ ∀ F : Finset I, F ⊂ E → ¬ Drops M F

/-- Matrices on fixed labels with a minimal set of `e` rows whose deletion lowers the rank. -/
def family (X Y : Type) [Fintype X] [Fintype Y] (h e : ℕ) :=
  {M : Matrix X Y ℝ | Admissible M h ∧ ∃ E : Finset X, E.card = e ∧ Minimal M E}

/-- The product at the smallest width, `h + 2` columns and `3 * 2^(h-2)` rows. -/
def four (h : ℕ) := 3*(h+2)*2^(h-2)

/-- The product for `2h - t` columns and `2^(h-1) + 2^t` rows. -/
def pairs (h t : ℕ) := (2*h-t)*(2^(h-1)+2^t)

/-- The number of matrices on `a` row labels and `b` column labels. The quotient of
factorials is exact, and the last factor counts injections of `a - e` labels into
`2^(h-1)` positions. -/
theorem count (h e : ℕ) (hs : 5 ≤ h)
    (cols : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h)
    (high : max (four h) (pairs h 2) < Fintype.card I * Fintype.card J)
    (low : 1 ≤ e) (small : e ≤ 2) (one : Fintype.card J = 2*h → e = 1) :
    (family I J h e).ncard =
      (Fintype.card I).choose e * ((Fintype.card J).factorial / (Fintype.card J - h).factorial) *
        2^(Fintype.card I + h - 1) * (2^(h-1) : ℕ).descFactorial (Fintype.card I - e) := by
  sorry

/-! ## Deletions -/

/-- Deleting fewer than `l` rows never lowers the rank. -/
def Preserve (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → (remaining M E).rank = M.rank

/-- Two columns agree up to sign off the rows in `E`. -/
def Same (M : Matrix I J ℝ) (E : Finset I) (j k : J) : Prop :=
  ∃ b : Bool, ∀ i, i ∉ E → M i j = if b then -M i k else M i k

/-- Deleting fewer than `l` rows never makes two columns equal up to sign. -/
def Separate (M : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → ∀ j k, k ≠ j → ¬ Same M E j k

/-- The products of the two sizes under either requirement. -/
def products (h l : ℕ) (weaker : Bool) : Set ℕ :=
  {p | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (M : Matrix X Y ℝ),
    Admissible M h ∧ (if weaker then Separate M l else Preserve M l) ∧
    p = Fintype.card X * Fintype.card Y}

/-- The first requirement implies the second. -/
theorem weaker (M : Matrix I J ℝ) (l : ℕ) (cols : Distinct M.col) (safe : Preserve M l) :
    Separate M l := by
  sorry

/-- Tables exist exactly up to length `2^(h-2)`. The largest product is the larger one of
`four h` and `pairs h t`, where `t` is the least number with `l ≤ 2^t`. This includes `l = 1`,
where nothing is deleted. -/
theorem deletion (h l : ℕ) (hs : 5 ≤ h) (pos : 1 ≤ l) (weaker : Bool) :
    ((products h l weaker).Nonempty ↔ l ≤ 2^(h-2)) ∧
    (l ≤ 2^(h-2) →
      IsGreatest (products h l weaker) (max (four h) (pairs h (Nat.clog 2 l)))) := by
  sorry

/-- The difference of the two candidates, and which one is larger. -/
theorem crossover (h t : ℕ) (hs : 5 ≤ h) (room : t+2 ≤ h) :
    (pairs h t : ℤ) - four h = ((h : ℤ)-2*t-6)*2^(h-2) + (2*h-t)*2^t ∧
    four h < pairs h 0 ∧ pairs h (h-2) = four h ∧
    (1 ≤ t → (four h < pairs h t ↔ 2*t+6 ≤ h)) := by
  sorry

/-- Some values. An entry `(h, l, p)` says that `p` is the largest product at rank `h + 1`
when any `l - 1` rows can be lost. -/
theorem table (weaker : Bool) :
    ∀ p ∈ [(5,1,170), (5,2,168), (5,4,168), (5,8,168),
           (8,1,2064), (8,2,1950), (8,4,1920), (8,8,1920),
           (10,1,10260), (10,2,9766), (10,4,9288), (10,8,9216),
           (12,1,49176), (12,2,47150), (12,4,45144), (12,8,43176)],
      IsGreatest (products p.1 p.2.1 weaker) p.2.2 := by
  sorry

end FiniteMath.Verification.ProductFurther
