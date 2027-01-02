module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! # The two tests for a signed difference

Companion to Paper 11 on prescribed off-diagonal entries, Sections 2 and 3: Lemma 2.1, Proposition 2.2
and Lemma 3.1 for the matrix (4), defined entry by entry through the reverse scan. Positions are
counted from zero here, so `k - i` in the paper is the number `k - (i + 1)` of positions after `i`. -/

noncomputable section
namespace FiniteMath.Verification.SymmQuadraticSteps
open Matrix Finset
open scoped Classical

/-- The labels at one position: the affine functions `z ↦ u + v z` on a finite field. -/
def Label (F : Type) [Field F] : Type := {f : F → F // ∃ u v : F, ∀ z, f z = u + v * z}

instance (F : Type) [Field F] [Fintype F] : Fintype (Label F) :=
  inferInstanceAs (Fintype {f : F → F // ∃ u v : F, ∀ z, f z = u + v * z})

/-- The choices made before the matrix is written down, for `k` positions and `w` signed differences:
a finite field at each position, any order of the labels there, and different reserved evaluation
points for all later positions `t`, all `j` and both signs (`true` is `+`, `false` is `-`).
The values `point i t j σ` with `t ≤ i` are never used. -/
structure Choices (k w : ℕ) where
  F : Fin k → Type
  field : ∀ i, Field (F i)
  finite : ∀ i, Fintype (F i)
  order : ∀ i, LinearOrder (Label (F i))
  point : ∀ i : Fin k, Fin k → Fin w → Bool → F i
  distinct : ∀ (i t t' : Fin k) (j j' : Fin w) (σ σ' : Bool), i < t → i < t' →
    point i t j σ = point i t' j' σ' → t = t' ∧ j = j' ∧ σ = σ'

attribute [instance] Choices.field Choices.finite Choices.order

variable {k w : ℕ}

/-- The size `q_i` of the field at position `i`. -/
def Choices.q (S : Choices k w) (i : Fin k) : ℕ := Fintype.card (S.F i)

/-- The row and column indices: all words of `k` labels. -/
abbrev Choices.Word (S : Choices k w) : Type := ∀ i, Label (S.F i)

/-- The lexicographic order of the words. -/
def Before {S : Choices k w} (x y : S.Word) : Prop := ∃ i, (∀ h, h < i → x h = y h) ∧ x i < y i

/-- At position `i`, the evaluations of `x_i` and `y_i` reserved for `t`, `j`, `σ` agree. -/
def Agree {S : Choices k w} (x y : S.Word) (i t : Fin k) (j : Fin w) (σ : Bool) : Prop :=
  (x i).1 (S.point i t j σ) = (y i).1 (S.point i t j σ)

/-- The two reflections. -/
inductive Rule | symmetric | alternating

/-- `D_i = [x_i ≠ y_i]`. -/
def D {S : Choices k w} (x y : S.Word) (i : Fin k) : ℤ := if x i ≠ y i then 1 else 0

/-- `s_i` for either rule. -/
def s (R : Rule) {S : Choices k w} (x y : S.Word) (i : Fin k) : ℤ :=
  match R with
  | .symmetric => D x y i
  | .alternating => if x i < y i then 1 else if x i = y i then 0 else -1

/-- The initial bits `(P, N)` at position `t`, for the sign `e = ε_j`. -/
def start (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (e : ℤ) : ℤ × ℤ :=
  (if e * s R x y t = 1 then 1 else 0, if e * s R x y t = -1 then 1 else 0)

/-- The update of the two bits at a position `i` before `t`, by the table of the paper. (Both
evaluations never agree when `x_i ≠ y_i`, by Lemma 2.1.) -/
def update (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (i : Fin k)
    (b : ℤ × ℤ) : ℤ × ℤ :=
  let u : ℤ := D x y t * if s R x y i = 1 then 1 else 0
  let v : ℤ := D x y t * if s R x y i = -1 then 1 else 0
  if x i = y i then b
  else if Agree x y i t j true then (b.1, v)
  else if Agree x y i t j false then (u, b.2)
  else (u, u)

/-- The final bits: start at `t` and scan the positions before `t` in reverse order. (`foldr` applies
the last position of the list first.) -/
def bits (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (e : ℤ) : ℤ × ℤ :=
  ((List.finRange k).filter (· < t)).foldr (update R x y t j) (start R x y t e)

/-- `H = P - N`. -/
def H (R : Rule) {S : Choices k w} (x y : S.Word) (t : Fin k) (j : Fin w) (e : ℤ) : ℤ :=
  (bits R x y t j e).1 - (bits R x y t j e).2

variable {K : Type} [Field K]

/-- The matrix (4), with entries `∑ t, ∑ j, λ_j H_(t j)` in `K`. -/
def A (S : Choices k w) (R : Rule) (ε : Fin w → ℤ) (lam : Fin w → K) : Matrix S.Word S.Word K :=
  Matrix.of fun x y => ∑ t, ∑ j, lam j * (H R x y t j (ε j) : K)

/-- There are `q²` labels over a field with `q` elements. -/
theorem card_label (F : Type) [Field F] [Fintype F] :
    Fintype.card (Label F) = Fintype.card F ^ 2 := by
  sorry

/-- The construction can be started for all prime powers `q_i ≥ 2w(k-i)`. -/
theorem choices_exist (k w : ℕ) (q : Fin k → ℕ) (hq : ∀ i, IsPrimePow (q i))
    (large : ∀ i : Fin k, 2 * w * (k - (i.val + 1)) ≤ q i) :
    ∃ S : Choices k w, ∀ i, S.q i = q i := by
  sorry

/-- Lemma 2.1. Equal labels agree in all evaluations. Different labels agree in at most one, across all
later positions, summands and signs. -/
theorem one_match (S : Choices k w) (x y : S.Word) (i : Fin k) :
    (x i = y i → ∀ (t : Fin k) (j : Fin w) (σ : Bool), i < t → Agree x y i t j σ) ∧
    (x i ≠ y i → ∀ (t t' : Fin k) (j j' : Fin w) (σ σ' : Bool), i < t → i < t' →
      Agree x y i t j σ → Agree x y i t' j' σ' → t = t' ∧ j = j' ∧ σ = σ') := by
  sorry

/-- Proposition 2.2. Let `a` and `l_j` be in `L`, let `ε_j` be `1` or `-1`, and let
`a = ∑ j, ε_j λ_j` with `λ_j = l_j - a`. For any choices the matrix is hollow, has the chosen reflection
and has its entries above the diagonal, in the lexicographic order of the words, in `L`. -/
theorem correct (S : Choices k w) (R : Rule) (L : Finset K) (a : K) (ha : a ∈ L)
    (l : Fin w → K) (hl : ∀ j, l j ∈ L) (ε : Fin w → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (signed : a = ∑ j, (ε j : K) * (l j - a)) :
    (∀ x, A S R ε (fun j => l j - a) x x = 0) ∧
    (∀ x y, A S R ε (fun j => l j - a) y x =
      match R with
      | .symmetric => A S R ε (fun j => l j - a) x y
      | .alternating => -A S R ε (fun j => l j - a) x y) ∧
    ∀ x y, Before x y → A S R ε (fun j => l j - a) x y ∈ L := by
  sorry

/-- Lemma 3.1. The rank of the same matrix over `K`, for any coefficients. -/
theorem pieces (S : Choices k w) (R : Rule) (ε : Fin w → ℤ) (lam : Fin w → K) :
    (A S R ε lam).rank ≤ 2 * w * ∑ i : Fin k, (∏ h ∈ univ.filter (· < i), S.q h) * S.q i ^ 2 *
      (1 + ∑ t ∈ univ.filter (i < ·), S.q t ^ 2) := by
  sorry

end FiniteMath.Verification.SymmQuadraticSteps
