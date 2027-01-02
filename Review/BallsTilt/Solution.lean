module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.BallsTiltProof.Numbers

@[expose] public section

/-! # A sufficient condition for a tilt

Companion to Paper 8, Rank distance in regular binary matrices, the lemma on tilting the law of the
rows by exp(-D). The rows are divided into groups g of about K = ⌈(log n)^(2/3)⌉ rows. The number of
ones in each column of each group is given, and every row has d ones. Under these conditions the
fillings of the groups are independent and uniform. If every column can change D only a little, then
the law tilted by exp(-D) is still admissible: an event on few groups keeps nearly its probability
when all other groups are fixed. -/

noncomputable section
namespace FiniteMath.Verification.BallsTilt
open Finset
open scoped Classical

/-! ## Admissible laws -/

section laws
variable {G : Type} [Fintype G] {X : G → Type} [∀ g, Fintype (X g)]

/-- The probability of E under the law with weights W. -/
def pr (W : (∀ g, X g) → ℝ) (E : (∀ g, X g) → Prop) : ℝ := ∑ x with E x, W x

/-- The product law. -/
def product (w : ∀ g, X g → ℝ) (x : ∀ g, X g) : ℝ := ∏ g, w g (x g)

/-- E depends only on the groups in F. -/
def Only (F : Finset G) (E : (∀ g, X g) → Prop) : Prop := ∀ x y : ∀ g, X g, (∀ g ∈ F, x g = y g) → (E x ↔ E y)

/-- The probability of E under W after fixing the groups outside F as in x₀. -/
def conditional (W : (∀ g, X g) → ℝ) (F : Finset G) (x₀ : ∀ g, X g) (E : (∀ g, X g) → Prop) : ℝ :=
  pr W (fun x => (∀ g, g ∉ F → x g = x₀ g) ∧ E x) / pr W (fun x => ∀ g, g ∉ F → x g = x₀ g)

/-- W is a law with full support, and after fixing all but at most k groups any event on the free
groups of original probability p has probability p up to alpha p + beta, uniformly. -/
structure Admissible (w : ∀ g, X g → ℝ) (W : (∀ g, X g) → ℝ) (k : ℕ) (α β : ℝ) : Prop where
  full : ∀ x, 0 < W x
  one : ∑ x, W x = 1
  close : ∀ F : Finset G, #F ≤ k → ∀ x₀ : ∀ g, X g, ∀ E, Only F E →
    |conditional W F x₀ E - pr (product w) E| ≤ α * pr (product w) E + β

end laws

/-! ## Fillings of the groups -/

/-- The size of the groups is K or K + 1 with K = ⌈(log n)^(2/3)⌉. -/
def size (n : ℕ) : ℕ := ⌈Real.log n ^ (2 / 3 : ℝ)⌉₊

variable {G : Type} [Fintype G] {n : ℕ}

/-- A table with n columns: for each group g a binary matrix with k g rows. -/
abbrev Table (k : G → ℕ) (n : ℕ) := ∀ g, Fin (k g) → Fin n → Bool

/-- The fillings of the group g: T g j ones in the column j, and d ones in every row. -/
abbrev Filling (k : G → ℕ) (T : G → Fin n → ℕ) (d : ℕ) (g : G) :=
  {y : Fin (k g) → Fin n → Bool // (∀ j, #{i | y i j = true} = T g j) ∧ ∀ i, #{j | y i j = true} = d}

variable {k : G → ℕ}

/-- The table of given fillings of all groups. -/
def table {T : G → Fin n → ℕ} {d : ℕ} (x : ∀ g, Filling k T d g) : Table k n := fun g => (x g).1

/-- The uniform law on the fillings of a group. -/
def uniform (k : G → ℕ) (T : G → Fin n → ℕ) (d : ℕ) (g : G) (_ : Filling k T d g) : ℝ := 1 / Fintype.card (Filling k T d g)

/-- The tables y' obtained from y by a new draw of the column j in the groups F: the numbers of ones
are again T, and nothing changes outside the column j or outside the groups F. The row sums are not
preserved. -/
def Redraw (T : G → Fin n → ℕ) (F : Finset G) (j : Fin n) (y y' : Table k n) : Prop :=
  (∀ g j, #{i | y' g i j = true} = T g j) ∧ (∀ g, g ∉ F → y' g = y g) ∧ ∀ g i j', j' ≠ j → y' g i j' = y g i j'

/-- The decrease of D on replacing the column j of the groups F so as to minimize D. -/
def decrease (T : G → Fin n → ℕ) (D : Table k n → ℝ) (F : Finset G) (j : Fin n) (y : Table k n) : ℝ :=
  D y - sInf (D '' {y' | Redraw T F j y y'})

/-- The law of the fillings with weights exp(-D) f, normalized. -/
def tilted {T : G → Fin n → ℕ} {d : ℕ} (D : Table k n → ℝ) (f : (∀ g, Filling k T d g) → ℝ) (x : ∀ g, Filling k T d g) : ℝ :=
  Real.exp (-D (table x)) * f x / ∑ y, Real.exp (-D (table y)) * f y

lemma conv {k : G → ℕ} {T : G → Fin n → ℕ} {d l : ℕ} {W : (∀ g, Filling k T d g) → ℝ} {α β : ℝ} (h : BallsAbs.Admissible (_root_.BallsTilt.unif k T d) W l α β) :
    Admissible (uniform k T d) W l α β := ⟨h.full, h.one, h.close⟩

/-- For every number l of free groups (l = 2 h in the paper), every eps > 0 and A there are delta > 0
and n₀ such that the following holds for n ≥ n₀. Let the groups have at most K + 1 rows, and let D be
a function of the tables such that, for any l free groups F, and any table with d ones in each row
outside F and T g j ones in the column j of the group g, the squares of the decreases of D, one for
each column j, have sum at most n^(-1/4 + delta). Let f be a positive factor that varies by a factor
of at most 1 + delta when at most l groups are refilled. Then the law with weights exp(-D) f is
admissible with errors eps and n^(-A). -/
theorem tilt (l A : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : Type) [Fintype G] (k : G → ℕ) (T : G → Fin n → ℕ) (d : ℕ), (∀ g, 1 ≤ k g ∧ k g ≤ size n + 1) →
      Nonempty (∀ g, Filling k T d g) →
    ∀ (D : Table k n → ℝ) (f : (∀ g, Filling k T d g) → ℝ),
      (∀ F : Finset G, #F ≤ l → ∀ y : Table k n, (∀ g j, #{i | y g i j = true} = T g j) →
        (∀ g, g ∉ F → ∀ i, #{j | y g i j = true} = d) → ∑ j, decrease T D F j y ^ 2 ≤ (n : ℝ) ^ (-(1 / 4) + δ : ℝ)) →
      (∀ x, 0 < f x) →
      (∀ F : Finset G, #F ≤ l → ∀ x y : ∀ g, Filling k T d g, (∀ g, g ∉ F → x g = y g) → f x ≤ (1 + δ) * f y) →
        Admissible (uniform k T d) (tilted D f) l ε (1 / (n : ℝ) ^ A) := by obtain ⟨δ, d0, H⟩ := _root_.BallsTilt.tilt l A hε; obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 H; exact ⟨δ, d0, n₀, fun n hn G _ k T d hk hne D f hV f0 hf => conv (H n hn G k T d hk hne D f hV f0 hf)⟩

end FiniteMath.Verification.BallsTilt
