module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # A search for the value 507

At most four points on one side of a core of nine points. Each core point is seen by a set of points, its
column. The search adds the columns one by one. The state holds the powers `2^|common I|` for the nonempty
sets `I` of points of one level, packed in one number with 12 binary digits for each. -/

namespace CliqueTopology.Windows

/-- Numbers below 4096, packed in one number. -/
def pack {ι : Type} : List ι → (ι → ℕ) → ℕ
  | [], _ => 0
  | I :: l, f => f I + 4096 * pack l f

/-- The number with a one in each of 20 places. -/
def units : ℕ := (4096^20-1)/4095

/-- With at most `r` further columns the sum of the state `x` cannot become 507. Either it is larger, or it
stays smaller, since a column at most doubles the numbers in `u` and leaves the others as they are, or it
stays even, since the numbers in `u` are even. -/
def stop (u r x : ℕ) : Bool :=
  Nat.blt 507 (x%4095) || Nat.blt (x%4095 + ((x &&& u)%4095)*(2^r-1)) 507 ||
    (Nat.beq (x%4095%2) 0 && Nat.beq (x &&& u &&& units) 0)

/-- Add any number of columns of one kind `m`, at most `r`, and go on with `next`. -/
def loop (next : ℕ → ℕ → Bool) (m u : ℕ) : ℕ → ℕ → Bool
  | 0, x => stop u 0 x || next 0 x
  | r+1, x => stop u (r+1) x || (next (r+1) x && loop next m u r (x + (x &&& m)))

/-- The search through the kinds of columns in the list, with at most `r` columns. -/
def go : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, x => !(Nat.beq (x%4095) 507)
  | (m, u) :: l, r, x => loop (go l) m u r x

/-- The packed kinds of columns, each with the union of itself and all later ones. -/
def codes {ι : Type} (F : List ι) : List (ι → Bool) → List (ℕ × ℕ)
  | [] => []
  | b :: l => (pack F fun I => if b I then 4095 else 0,
      pack F fun I => if (b :: l).any (fun c => c I) then 4095 else 0) :: codes F l

/-- All sets of points. -/
def subsets (s : ℕ) : List (Finset (Fin s)) :=
  (List.range (2^s)).reverse.map fun k => Finset.univ.filter fun i : Fin s => k.testBit i.val = true

variable {s : ℕ}

/-- The nonempty sets of points of one level. Here `ρ` gives the levels, farthest last. -/
def flats (ρ : Fin s → ℕ) : List (Finset (Fin s)) :=
  (subsets s).filter fun S => decide (S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y)

/-- The columns that are possible, since nearer points see more. -/
def columns (ρ : Fin s → ℕ) : List (Finset (Fin s)) :=
  (subsets s).filter fun S => decide (∀ x y, ρ x < ρ y → y ∈ S → x ∈ S)

/-- The kinds of columns, as sets of the sets of points that they contain. -/
def kinds (ρ : Fin s → ℕ) : List (Finset (Fin s) → Bool) := (columns ρ).map fun S I => decide (I ⊆ S)

/-- The search with these levels. -/
def search (ρ : Fin s → ℕ) : Prop :=
  go (codes (flats ρ) (kinds ρ)) 9 (pack (flats ρ) fun _ => 1) = true

theorem search_1 : search ![0] := by unfold search; decide +kernel
theorem search_11 : search ![0, 1] := by unfold search; decide +kernel
theorem search_2 : search ![0, 0] := by unfold search; decide +kernel
theorem search_111 : search ![0, 1, 2] := by unfold search; decide +kernel
theorem search_12 : search ![0, 1, 1] := by unfold search; decide +kernel
theorem search_21 : search ![0, 0, 1] := by unfold search; decide +kernel
theorem search_3 : search ![0, 0, 0] := by unfold search; decide +kernel
theorem search_1111 : search ![0, 1, 2, 3] := by unfold search; decide +kernel
theorem search_112 : search ![0, 1, 2, 2] := by unfold search; decide +kernel
theorem search_121 : search ![0, 1, 1, 2] := by unfold search; decide +kernel
theorem search_13 : search ![0, 1, 1, 1] := by unfold search; decide +kernel
theorem search_211 : search ![0, 0, 1, 2] := by unfold search; decide +kernel
theorem search_22 : search ![0, 0, 1, 1] := by unfold search; decide +kernel
theorem search_31 : search ![0, 0, 0, 1] := by unfold search; decide +kernel

end CliqueTopology.Windows
