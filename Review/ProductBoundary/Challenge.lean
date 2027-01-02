module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Counting at a maximal pair

At a maximal pair `(a, q)` the counts `C_d(a-1, q-1)` and `J_d(a, b, q)` of zero-one matrices are
sums over words, that is, over threshold graphs. Each word counts the choices of `b` stable sets
whose vectors span, divided by a product of factorials. The number of choices is known until the
first size at which some choice of omitted columns lowers the rank. -/

noncomputable section
namespace FiniteMath.Verification.ProductBoundary

open scoped Nat

/-- A zero-one matrix with distinct nonzero rows and distinct nonzero columns. -/
def Basic {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : Prop :=
  (∀ x y, M x y = 0 ∨ M x y = 1) ∧ Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ x, M.row x ≠ 0) ∧ ∀ y, M.col y ≠ 0

/-- The number of zero-one vectors in the column span, zero included. -/
def capacity {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : ℕ :=
  {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)}.ncard

/-- `C_d(i,j)`. -/
def C (d i j : ℕ) : ℕ := {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d}.ncard

/-- `J_d(a,b,q)` for `a, b ≥ 1`: the basic matrices with `a - 1` rows, `b - 1` columns,
rank `d` and capacity `q`. -/
def J (d a b q : ℕ) : ℕ :=
  {M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}.ncard

/-- The sets `F_d` of maximal pairs. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-! ## Words -/

/-- The graph of a word. The letter `true`, or `U`, adds a vertex that is joined to all earlier
ones, and `false`, or `I`, a vertex without neighbours. -/
def graph (w : List Bool) : SimpleGraph (Fin w.length) where
  Adj i j := i ≠ j ∧ w[max i.val j.val]? = some true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The numbers of cliques and of stable sets, with the empty set in both. -/
def counts {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ × ℕ :=
  ({S : Set (Fin m) | G.IsClique S}.ncard, {S : Set (Fin m) | G.IsIndepSet S}.ncard)

/-- The first letter has no effect. It is the same as the second one, and `I` if there is no
second one. -/
def Normal (w : List Bool) : Prop := (∀ x y u, w = x :: y :: u → x = y) ∧ w ≠ [true]

/-- The words of length `d` for the pair `p`. -/
def words (d : ℕ) (p : ℕ × ℕ) : Set (List Bool) :=
  {w | w.length = d ∧ Normal w ∧ counts (graph w) = p}

/-- The lengths of the runs of equal letters. -/
def runs : List Bool → List ℕ
  | [] => []
  | [_] => [1]
  | x :: y :: w => match runs (y :: w) with
    | [] => [1]
    | r :: l => if x = y then (r+1) :: l else 1 :: r :: l

/-- `(r₁ + 1)! r₂! ⋯ r_k!`. -/
def runProduct : List ℕ → ℕ
  | [] => 1
  | r :: l => (r+1)! * (l.map Nat.factorial).prod

/-- `A(w)`. -/
def A (w : List Bool) : ℕ := 2^w.length * runProduct (runs w)

/-- The vector `(1, 1_D)`. -/
def vector {d : ℕ} (D : Finset (Fin d)) : Fin (d+1) → ℝ := Fin.cons 1 fun i => if i ∈ D then 1 else 0

/-- `L_w(b)`, the number of sets of `b` stable sets whose vectors span. -/
def L (w : List Bool) (b : ℕ) : ℕ :=
  {S : Finset (Finset (Fin w.length)) | (∀ D ∈ S, (graph w).IsIndepSet (D : Set (Fin w.length))) ∧
    S.card = b ∧ Submodule.span ℝ (vector '' (S : Set (Finset (Fin w.length)))) = ⊤}.ncard

/-- The words are the isomorphism classes of the graphs with the given two numbers. -/
theorem one_word {d : ℕ} {p : ℕ × ℕ} (h : p ∈ front d) :
    (words d p).Finite ∧ ∀ G : SimpleGraph (Fin d), counts G = p →
      ∃! w, w ∈ words d p ∧ Nonempty (G ≃g graph w) := by
  sorry

/-- The count with `b` columns and capacity `q`. -/
theorem some_columns {d a b q : ℕ} (h : (a, q) ∈ front d) (hb : 1 ≤ b) :
    (J d a b q : ℚ) = a ! * b ! * ∑ᶠ w ∈ words d (a, q), (L w b : ℚ) / A w := by
  sorry

/-- The count with all columns. -/
theorem all_columns {d a q : ℕ} (hd : 1 ≤ d) (h : (a, q) ∈ front d) :
    (C d (a-1) (q-1) : ℚ) = a ! * q ! * ∑ᶠ w ∈ words d (a, q), 1 / (A w : ℚ) := by
  sorry

/-- The first loss: `l` is the number `λ`, and `e` the number of ways. For the word with all
letters `I` these are `2^(d-1)` and `d(d+1)`. Another word is `w' U^r I^t` with `r ≥ 1`, and `w'`
is empty or ends in `I`. Then `l = 2^t`, and `e = r + 1` if `w'` is empty and `e = r` if not. -/
def FirstLoss (w : List Bool) (l e : ℕ) : Prop :=
  (∃ d, w = List.replicate (d+1) false ∧ l = 2^d ∧ e = (d+1)*(d+2)) ∨
    ∃ u r t, 1 ≤ r ∧ w = u ++ List.replicate r true ++ List.replicate t false ∧ l = 2^t ∧
      (u = [] ∧ e = r+1 ∨ u.getLast? = some false ∧ e = r)

/-- Every word has such numbers. -/
theorem first_loss {w : List Bool} (h : w ≠ []) : ∃ l e, FirstLoss w l e := by
  sorry

/-- The number of choices after omitting at most `λ` columns. -/
theorem omitted {d a q l e j : ℕ} {w : List Bool} (hw : w ∈ words d (a, q))
    (h : FirstLoss w l e) (hj : j ≤ l) :
    j ≤ q ∧ (L w (q - j) : ℤ) = q.choose j - if j < l then 0 else (e : ℤ) := by
  sorry

/-- The example with `d = 6`. -/
theorem example_six : (18, 20) ∈ front 6 ∧ words 6 (18, 20) = {[true, true, true, true, false, false]} ∧
    A [true, true, true, true, false, false] = 15360 ∧
    FirstLoss [true, true, true, true, false, false] 4 5 ∧
    (C 6 17 19 : ℚ) = 18 ! * 20 ! / 15360 ∧
    L [true, true, true, true, false, false] 17 = Nat.choose 20 3 ∧
    L [true, true, true, true, false, false] 16 = Nat.choose 20 4 - 5 := by
  sorry

end FiniteMath.Verification.ProductBoundary
