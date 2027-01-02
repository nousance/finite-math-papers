module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! # A pair and a four-circuit on five or six labels, by finite evaluation

Words and sign patterns are numbers, read through their binary digits. Label l belongs to the
circuit when it differs from j and, for six labels, also from i. -/

namespace FiniteMath.Boundary.Expansion.Supp.Second

def inside (s i j l : ℕ) : Bool := !Nat.beq l j && (Nat.beq s 5 || !Nat.beq l i)

def count (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bif p n then Nat.succ (count p n) else count p n

def fold (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (fold f n) (f n)

def all (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && all p n

/-- The word w satisfies both equations. -/
def ok (s i j : ℕ) (o : Bool) (c w : ℕ) : Bool :=
  Nat.testBit w j == (o == Nat.testBit w i) &&
    Nat.beq (count (fun l => inside s i j l && Nat.testBit c l == Nat.testBit w l) s) 2

/-- The square of the sum of the signs of a word. -/
def square (s w : ℕ) : ℕ := let a := Nat.mul 2 (count (Nat.testBit w) s); Nat.pow (a - s + (s - a)) 2

/-- One thousand for each accepted word, plus the squares of the sums. -/
def stats (s i j : ℕ) (o : Bool) (c : ℕ) : ℕ :=
  fold (fun w => bif ok s i j o c w then Nat.add 1000 (square s w) else 0) (2^s)

/-- The sign outside the circuit and at its first label is positive. -/
def normal (s i j c : ℕ) : Bool :=
  all (fun l => Nat.testBit c l || (inside s i j l && !all (fun k => !inside s i j k) l)) s

def unit (b : Bool) : ℤ := bif b then 1 else -1

def csum (s i j c : ℕ) : ℤ := 2 * (count (fun l => inside s i j l && Nat.testBit c l) s : ℤ) - 4

/-- The sum of `(∑ y)^2 - s` over the accepted words. -/
def value (s i j : ℕ) (o : Bool) (c : ℕ) : ℤ :=
  if s = 5 then 16 * unit o - 4 * unit o * unit (Nat.testBit c i) * csum s i j c -
    2 * (csum s i j c ^ 2 - 4) else 24 * unit o - 4 * (csum s i j c ^ 2 - 4)

def number (s : ℕ) : ℤ := if s = 5 then 6 else 12

def codes (s : ℕ) (p : ℕ → ℕ → Bool → ℕ → Bool) : Bool :=
  all (fun j => all (fun i => all (fun c => !normal s i j c || (p i j true c && p i j false c))
    (2^s)) j) s

theorem stats_five : codes 5 (fun i j o c =>
    decide ((stats 5 i j o c : ℤ) = 1000 * number 5 + (value 5 i j o c + 5 * number 5))) = true := by
  decide +kernel

theorem stats_six : codes 6 (fun i j o c =>
    decide ((stats 6 i j o c : ℤ) = 1000 * number 6 + (value 6 i j o c + 6 * number 6))) = true := by
  decide +kernel

theorem inside_five : all (fun j => all (fun i => Nat.beq (count (inside 5 i j) 5) 4) j) 5 = true := by
  decide +kernel

theorem inside_six : all (fun j => all (fun i => Nat.beq (count (inside 6 i j) 6) 4) j) 6 = true := by
  decide +kernel

theorem value_five : codes 5 (fun i j o c =>
    decide (0 ≤ value 5 i j o c + 5 * number 5 ∧ value 5 i j o c + 5 * number 5 < 500)) = true := by
  decide +kernel

theorem value_six : codes 6 (fun i j o c =>
    decide (0 ≤ value 6 i j o c + 6 * number 6 ∧ value 6 i j o c + 6 * number 6 < 500)) = true := by
  decide +kernel

theorem all_iff {p : ℕ → Bool} {n : ℕ} : all p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
      · exact h2 x h
      · exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun x hx => h x (hx.trans (Nat.lt_succ_self n))⟩

theorem fold_eq (f : ℕ → ℕ) (n : ℕ) : fold f n = ∑ w ∈ Finset.range n, f w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem count_eq (p : ℕ → Bool) (n : ℕ) :
    count p n = ∑ l ∈ Finset.range n, if p l = true then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, count]
    cases p n <;> simp

variable {s i j c : ℕ}

theorem inside_count (hs : s = 5 ∨ s = 6) (hi : i < j) (hj : j < s) :
    count (inside s i j) s = 4 := by
  rcases hs with rfl | rfl
  · exact Nat.eq_of_beq_eq_true (all_iff.mp (all_iff.mp inside_five j hj) i hi)
  · exact Nat.eq_of_beq_eq_true (all_iff.mp (all_iff.mp inside_six j hj) i hi)

theorem codes_iff {p : ℕ → ℕ → Bool → ℕ → Bool} : codes s p = true ↔ ∀ j < s, ∀ i < j, ∀ c < 2^s,
    normal s i j c = true → ∀ o, p i j o c = true := by
  unfold codes
  simp only [all_iff]
  refine forall₂_congr fun j _ => forall₂_congr fun i _ => forall₂_congr fun c _ => ?_
  cases normal s i j c <;> simp [Bool.forall_bool, and_comm]

theorem stats_eq (hs : s = 5 ∨ s = 6) (hi : i < j) (hj : j < s) (hc : c < 2^s)
    (hn : normal s i j c = true) (o : Bool) :
    (stats s i j o c : ℤ) = 1000 * number s + (value s i j o c + s * number s) := by
  rcases hs with rfl | rfl
  · exact of_decide_eq_true (codes_iff.mp stats_five j hj i hi c hc hn o)
  · exact of_decide_eq_true (codes_iff.mp stats_six j hj i hi c hc hn o)

theorem value_bounds (hs : s = 5 ∨ s = 6) (hi : i < j) (hj : j < s) (hc : c < 2^s)
    (hn : normal s i j c = true) (o : Bool) :
    0 ≤ value s i j o c + s * number s ∧ value s i j o c + s * number s < 500 := by
  rcases hs with rfl | rfl
  · exact of_decide_eq_true (codes_iff.mp value_five j hj i hi c hc hn o)
  · exact of_decide_eq_true (codes_iff.mp value_six j hj i hi c hc hn o)

end FiniteMath.Boundary.Expansion.Supp.Second
