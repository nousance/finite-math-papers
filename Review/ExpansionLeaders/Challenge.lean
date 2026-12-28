module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.LeadingFamilies

open Module Finset
open scoped Classical

/-!
# Sign-spanned spaces at half the maximal sign count

A space V consists of the allowed real column vectors. Its codimension d
is the dimension of the relations. Each Boolean word specifies one sign
vector. The counts below are of distinct labelled spaces.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ}

def signs (x : Fin m → Bool) : Fin m → ℝ := fun i => if x i then 1 else -1

def words (V : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun x => signs x ∈ V

def HalfSection (d : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ (signs '' (words V : Set (Fin m → Bool))) = V ∧
    finrank ℝ V + d = m ∧ 2 * (words V).card = 2 ^ finrank ℝ V

def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1 : ℝ) ∉ V

/-- Forcing the i-th sign to zero retains both choices of its original
bit, so the two counts have the same sample size. -/
def gain (V : Space m) : ℝ :=
  ∑ i ∈ active V, (((univ : Finset (Fin m → Bool)).filter fun x =>
    Function.update (signs x) i 0 ∈ V).card : ℝ) / (words V).card

/-- Conditional sign correlations with the original orientations. -/
def sigma (V : Space m) : ℝ :=
  4 * (∑ x ∈ words V, ∑ i ∈ active V, ∑ j ∈ active V with i < j,
    signs x i * signs x j) / (words V).card

/-- The fibres of B are blocks of signed copies of the real variables y.
Choose a positive reference label in each block. F specifies all further
restrictions on y. -/
def SignedLift (V : Space m) (B : Fin m → Fin k) (o : Fin m → Bool)
    (F : (Fin k → ℝ) → Prop) : Prop :=
  (∀ j, ∃ i, B i = j ∧ o i = true) ∧
    ∀ x, x ∈ V ↔ ∃ y, F y ∧ ∀ i, x i = signs o i * y (B i)

def size (B : Fin m → Fin k) (j : Fin k) : ℕ :=
  (univ.filter fun i => B i = j).card

/-- Every block meeting the core is a singleton. All other blocks are
singletons or pairs, with precisely t pairs. -/
def Pairs (B : Fin m → Fin k) (A : Finset (Fin k)) (t : ℕ) : Prop :=
  (∀ j ∈ A, size B j = 1) ∧ (∀ j, size B j ≤ 2) ∧
    (univ.filter fun j => size B j = 2).card = t

def circuit (A : Finset (Fin k)) (i : Fin k) (ε : Fin k → Bool) (y : Fin k → ℝ) : Prop :=
  2 * signs ε i * y i = ∑ j ∈ A.erase i, signs ε j * y j

/-- Three classes of sizes 2, 2 and 4 in any order. -/
def Shape224 (A : Finset (Fin k)) (c : Fin k → Fin 3) : Prop :=
  let n := fun l => (A.filter fun j => c j = l).card
  (n 0 = 2 ∧ n 1 = 2 ∧ n 2 = 4) ∨ (n 0 = 2 ∧ n 1 = 4 ∧ n 2 = 2) ∨
    (n 0 = 4 ∧ n 1 = 2 ∧ n 2 = 2)

def equalSums (A : Finset (Fin k)) (c : Fin k → Fin 3)
    (ε : Fin k → Bool) (y : Fin k → ℝ) : Prop :=
  let t := fun l => ∑ j ∈ A with c j = l, signs ε j * y j
  t 0 = t 2 ∧ t 1 = t 2

/-- Bounds on every sign-spanned space at the cutoff, including the
stronger bound at positive gain and the defect-one exception. -/
theorem support_gain :
    ∀ (m d : ℕ) (V : Space m), HalfSection d V →
      d+4 ≤ (active V).card ∧ (active V).card ≤ 2*d+4 ∧
      (gain V = 0 ∨ (gain V = 3/2 ∧ (active V).card ≤ 2*d+3)) ∧
      (d = 1 → (active V).card = 5 ∧ gain V = 3/2) := by
  sorry

/-- Positive gain occurs precisely for the five-term circuit with no
copy at its doubled coefficient. Other blocks can have any size. -/
theorem positive_gain :
    ∀ (m d : ℕ) (V : Space m), HalfSection d V ∧ gain V = 3/2 ↔
      ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (i : Fin k) (ε : Fin k → Bool), k+d = m+1 ∧ A.card = 5 ∧ i ∈ A ∧
          size B i = 1 ∧ SignedLift V B o (circuit A i ε) := by
  sorry

/-- At defect one the equation is on five of the original labels. -/
theorem defect_one :
    ∀ (m : ℕ) (V : Space m), HalfSection 1 V ↔
      ∃ (A : Finset (Fin m)) (i : Fin m) (ε : Fin m → Bool),
        A.card = 5 ∧ i ∈ A ∧ ∀ x, x ∈ V ↔ circuit A i ε x := by
  sorry

/-- L consists of the three equal signed sums and d−2 disjoint pairs. -/
theorem largest_support :
    ∀ (m d : ℕ) (V : Space m), HalfSection d V ∧ (active V).card = 2*d+4 ↔
      2 ≤ d ∧ ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (c : Fin k → Fin 3) (ε : Fin k → Bool), k+d = m+2 ∧ A.card = 8 ∧
          Shape224 A c ∧ Pairs B A (d-2) ∧ SignedLift V B o (equalSums A c ε) := by
  sorry

/-- U consists of the five-term circuit and d−1 disjoint pairs. -/
theorem largest_positive :
    ∀ (m d : ℕ) (V : Space m),
      HalfSection d V ∧ (active V).card = 2*d+3 ∧ gain V = 3/2 ↔
      1 ≤ d ∧ ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (i : Fin k) (ε : Fin k → Bool), k+d = m+1 ∧ A.card = 5 ∧ i ∈ A ∧
          Pairs B A (d-1) ∧ SignedLift V B o (circuit A i ε) := by
  sorry

/-- At defect two, the sharpness term attaches one copy to any of the
four ordinary coefficients of the five-term circuit. -/
theorem sharp_support :
    ∀ (m : ℕ) (V : Space m), HalfSection 2 V ∧ (active V).card = 6 ∧ gain V = 3/2 ↔
      ∃ (k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (A : Finset (Fin k))
        (i j : Fin k) (ε : Fin k → Bool), k+1 = m ∧ A.card = 5 ∧ i ∈ A ∧ j ∈ A ∧
          j ≠ i ∧ size B j = 2 ∧ (∀ l, l ≠ j → size B l = 1) ∧
          SignedLift V B o (circuit A i ε) := by
  sorry

/-- The exact numbers of labelled spaces, including placements and all
orientations. The first family is empty for defect one. -/
theorem family_counts :
    ∀ m d : ℕ, 1 ≤ d → ∃ L U S : Finset (Space m),
      (∀ V, V ∈ L ↔ HalfSection d V ∧ (active V).card = 2*d+4) ∧
      (∀ V, V ∈ U ↔ HalfSection d V ∧ (active V).card = 2*d+3 ∧ gain V = 3/2) ∧
      (∀ V, V ∈ S ↔ HalfSection 2 V ∧ (active V).card = 6 ∧ gain V = 3/2) ∧
      (L.card : ℝ) = (m.choose (2*d+4) : ℝ) * (2*d+4).factorial *
        (if 2 ≤ d then 2 / (3 * ((d-2).factorial : ℝ)) else 0) ∧
      (U.card : ℝ) = (m.choose (2*d+3) : ℝ) * (2*d+3).factorial *
        (2 / (3 * ((d-1).factorial : ℝ))) ∧
      S.card = m.choose 6 * 1920 := by
  sorry

/-- Adding free labels and relabelling the others preserves gain and
conditional pair correlations for each fixed orientation. -/
theorem placement :
    ∀ (m s : ℕ) (p : Fin s ↪ Fin m) (T : Space s) (V : Space m),
      (∀ x, x ∈ V ↔ (fun j => x (p j)) ∈ T) →
        gain V = gain T ∧ sigma V = sigma T := by
  sorry

/-- A system of signed copies alone cannot accept an active single zero. -/
theorem copies_gain :
    ∀ (m k : ℕ) (B : Fin m → Fin k) (o : Fin m → Bool) (V : Space m),
      SignedLift V B o (fun _ => True) → gain V = 0 := by
  sorry

end FiniteMath.Boundary.Verification.LeadingFamilies
end
