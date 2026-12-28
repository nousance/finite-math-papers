module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # Finite lower bounds for symmetric binary matrices

Paper 11, Propositions 2.1 and 2.4. Rank is over the rationals, both
counts use labelled vertices and there is no implicit order threshold.
The parameter `hollow` forces zeros on the diagonal when it is true.
The parameter `exactRank` asks for rank exactly `t` when it is true. -/

noncomputable section
namespace FiniteMath.Verification.SymmetricLower
open Finset
open scoped Classical

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

variable {n : ℕ}

def rational (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

def freeEdges (n a b : ℕ) : ℕ :=
  a.choose 2 + a * (n - a) + b.choose 2

/-- The first `a` vertices are hubs. The next `b` form the inner block. -/
def allowed (a b : ℕ) (i j : Fin n) : Prop :=
  i.val < a ∨ j.val < a ∨ (i.val < a+b ∧ j.val < a+b)

def edges (n a b : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ allowed a b p.1 p.2

def supported (X : Board n) (a b : ℕ) : Prop :=
  Good X true ∧ ∀ i j, X i j = true → allowed a b i j

/-- A fixed list of positions suffices for *every* assignment elsewhere.
The last-stage bits may depend on the input. Realizing the choices at the
specified positions also lets the original choice be read back. -/
theorem reserve (n a b : ℕ) (h : 2*a+b ≤ n) (hb : b ≠ 1) :
    ∃ R : Finset ↥(edges n a b), R.card ≤ 2*a+b ∧
      ∀ u : ↥(edges n a b) → Bool, ∃ X : Board n,
        supported X a b ∧ (rational X).rank = 2*a+b ∧
        ∀ p : ↥(edges n a b), p ∉ R → X p.val.1 p.val.2 = u p := by
  sorry

/-- Fixed input positions and a construction. The first chooses distinct edges before
seeing the bits. The second builds an admissible graph and the bits can
be decoded by reading precisely those entries, in order. -/
theorem prescribe (n a b : ℕ) (h : 2*a+b ≤ n) (hb : b ≠ 1) :
    ∃ (f : Fin (freeEdges n a b - (2*a+b)) ↪ ↥(edges n a b))
      (build : (Fin (freeEdges n a b - (2*a+b)) → Bool) → Board n),
      ∀ u, supported (build u) a b ∧ (rational (build u)).rank = 2*a+b ∧
        ∀ i, build u (f i).val.1 (f i).val.2 = u i := by
  sorry

/-- Allow all edges meeting a fixed set of `a` hubs, and all edges inside
a disjoint set of `b` vertices. At most `2a+b` dimensions are used. -/
theorem cumulative (n a b : ℕ) (h : a + b ≤ n) (hollow : Bool) :
    2 ^ freeEdges n a b ≤ (family n (2*a+b) hollow false).card := by
  sorry

/-- If `2a+b≤n` and `b≠1`, changing at most `2a+b` prescribed edge bits
suffices to attain this rank. The count below is the resulting bound. -/
theorem exact_family (n a b : ℕ) (h : 2*a+b ≤ n) (hb : b ≠ 1) (hollow : Bool) :
    2 ^ (freeEdges n a b - (2*a+b)) ≤ (family n (2*a+b) hollow true).card := by
  sorry

/-- In bits, log count ≥ max(t²/2, nt/2-t²/8) − 2n. Clear eighths before
exponentiating so the statement uses only integers, with both diagonal
conventions and both kinds of rank constraint. -/
theorem lower (n t : ℕ) (ht : 2 ≤ t) (hn : t ≤ n) (hollow exactRank : Bool) :
    2 ^ max (4*t^2) (4*n*t-t^2) ≤
      2 ^ (16*n) * (family n t hollow exactRank).card ^ 8 := by
  sorry

/-- The all-zero matrix is the only rank-zero matrix. -/
theorem zero (n : ℕ) (hollow : Bool) : (family n 0 hollow true).card = 1 := by
  sorry

/-- A nonempty graph has rank at least two. -/
theorem one_hollow (n : ℕ) : (family n 1 true true).card = 0 := by
  sorry

/-- With the diagonal free, each nonempty vertex subset gives one matrix of rank one. -/
theorem one_free (n : ℕ) : (family n 1 false true).card = 2^n-1 := by
  sorry

end FiniteMath.Verification.SymmetricLower
