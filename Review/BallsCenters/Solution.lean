module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Review.BallsConcentrateProof.Shapes

@[expose] public section

/-! # The centers X₀, X₂, X₄, ... and their errors

Companion to Paper 8, The largest rank balls in regular binary matrices, Section 4: which tables have
no errors or a rectangle of errors at their best signs, up to permutations of rows and of columns. -/

noncomputable section
namespace FiniteMath.Verification.BallsCenters
open Finset
open scoped Classical

/-- Every line of a square of order n is half full. -/
def HalfFull {n : ℕ} (X : Fin n → Fin n → Bool) : Prop :=
  (∀ i, 2 * #{k | X i k = true} = n) ∧ ∀ k, 2 * #{i | X i k = true} = n

/-- The errors of the signs s, t: cells with a one at equal signs or a zero at opposite signs. -/
def errors {n : ℕ} (X : Fin n → Fin n → Bool) (s t : Fin n → Bool) : Finset (Fin n × Fin n) :=
  {c | X c.1 c.2 ≠ xor (s c.1) (t c.2)}

/-- Signs with the fewest errors. -/
def Best {n : ℕ} (X : Fin n → Fin n → Bool) (s t : Fin n → Bool) : Prop :=
  ∀ s' t', #(errors X s t) ≤ #(errors X s' t')

/-- X₀: two all-one diagonal blocks of side h. -/
def blocks (h : ℕ) (i j : Fin (2 * h)) : Bool := decide ((i : ℕ) < h ↔ (j : ℕ) < h)

/-- X₀ with the rectangle I × J turned over. -/
def switched (h : ℕ) (I J : Finset (Fin (2 * h))) (i j : Fin (2 * h)) : Bool :=
  if i ∈ I ∧ j ∈ J then !blocks h i j else blocks h i j

/-- A set of 2k lines, half of them in each block. -/
def Half (h k : ℕ) (S : Finset (Fin (2 * h))) : Prop :=
  #{i ∈ S | i.val < h} = k ∧ #{i ∈ S | ¬ i.val < h} = k

/-- H is a full j × 2 rectangle. -/
def IsRect {a b : ℕ} (j : ℕ) (H : Finset (Fin a × Fin b)) : Prop :=
  ∃ (J : Finset (Fin a)) (w w' : Fin b), #J = j ∧ w ≠ w' ∧ H = J ×ˢ {w, w'}

/-- At X_j, j = 2k, the errors of any best signs are the rectangle itself once n = 2h > 4j. -/
theorem errors_at_center {h k : ℕ} (hk : 8 * k < 2 * h) {I J : Finset (Fin (2 * h))}
    (hI : Half h k I) (hJ : Half h 1 J) {s t : Fin (2 * h) → Bool} (hb : Best (switched h I J) s t) :
    errors (switched h I J) s t = I ×ˢ J := BallsConc.switched_errs hk hI hJ hb

/-- Signs with fewer than n/2 errors are the best, and all best signs have the same errors. -/
theorem far_apart {n : ℕ} {X : Fin n → Fin n → Bool} {s t : Fin n → Bool}
    (h : 2 * #(errors X s t) < n) (s' t' : Fin n → Bool) :
    errors X s' t' = errors X s t ∨ #(errors X s t) < #(errors X s' t') := BallsConc.unique_errs h s' t'

/-- No errors means X₀ up to permutations. -/
theorem no_errors {h : ℕ} {X : Fin (2 * h) → Fin (2 * h) → Bool} (hX : HalfFull X)
    {s t : Fin (2 * h) → Bool} (hH : errors X s t = ∅) :
    ∃ e f : Equiv.Perm (Fin (2 * h)), ∀ i j, X i j = blocks h (e i) (f j) := BallsConc.no_errs hX hH

/-- A j × 2 rectangle of errors means that j = 2k is even and X is X_j up to permutations. -/
theorem rectangle_center {h j : ℕ} (hj : 1 ≤ j) (hjh : j < 2 * h) (h2 : 2 ≤ h)
    {X : Fin (2 * h) → Fin (2 * h) → Bool} (hX : HalfFull X) {s t : Fin (2 * h) → Bool}
    (hR : IsRect j (errors X s t)) :
    ∃ (k : ℕ) (I J : Finset (Fin (2 * h))) (e f : Equiv.Perm (Fin (2 * h))), j = 2 * k ∧
      Half h k I ∧ Half h 1 J ∧ ∀ i l, X i l = switched h I J (e i) (f l) := BallsConc.rect_errs hj hjh h2 hX hR

end FiniteMath.Verification.BallsCenters
