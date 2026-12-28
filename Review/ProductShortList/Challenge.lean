module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # A short list of graphs for the smaller count

The largest value of the smaller one of the numbers of cliques and of stable sets over all
graphs with `m` vertices, the empty set included in both, is close to the largest value on a
short list of graphs. A program finds the best graph on the list. It is written with operations
on integers that are counted. -/

noncomputable section
namespace FiniteMath.Verification.ProductShortList

def cliques {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsClique S}.ncard

def stableSets {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsIndepSet S}.ncard

/-- The largest smaller count over graphs with `m` vertices. -/
def M (m : ℕ) : ℕ :=
  sSup {n | ∃ G : SimpleGraph (Fin m), n = min (cliques G) (stableSets G)}

/-! ## Words -/

/-- The letter `true`, or `U`, adds a vertex that is joined to all earlier ones, and `false`, or
`I`, a vertex without neighbours. This is the effect on the two counts. -/
def step (x : Bool) (p : ℕ × ℕ) : ℕ × ℕ := if x then (2*p.1, p.2+1) else (p.1+1, 2*p.2)

/-- A word acts from left to right. -/
def run (w : List Bool) (p : ℕ × ℕ) : ℕ × ℕ := w.foldl (fun p x => step x p) p

/-- The word with the given lengths of runs. The first run consists of letters `I`. -/
def ofRuns : List ℕ → List Bool
  | [] => []
  | i :: l => List.replicate i false ++ match l with
    | [] => []
    | u :: l => List.replicate u true ++ ofRuns l

/-- The smaller count of a word. -/
def smaller (w : List Bool) : ℕ := min (run w (1,1)).1 (run w (1,1)).2

/-- The two counts of a word are those of a graph. -/
theorem words (w : List Bool) :
    ∃ G : SimpleGraph (Fin w.length), (cliques G, stableSets G) = run w (1,1) := by
  sorry

/-! ## The list -/

def x (m : ℕ) : ℝ := (m + Real.logb 2 (m/2)) / 2

/-- The runs of the words `I^s U^r`, `I^t U I^(s-t) U^(r-1)` with `1 ≤ t ≤ s`, and
`I U^2 I^(s-1) U^(r-2)`, for `r = m - s` and the three integers `s` next to `⌊x m⌋`. -/
def list (m : ℕ) : Set (List ℕ) :=
  {l | ∃ s : ℕ, ((s : ℤ) = ⌊x m⌋ - 1 ∨ (s : ℤ) = ⌊x m⌋ ∨ (s : ℤ) = ⌊x m⌋ + 1) ∧
    (l = [s, m-s] ∨ (∃ t, 1 ≤ t ∧ t ≤ s ∧ l = [t, 1, s-t, m-s-1]) ∨ l = [1, 2, s-1, m-s-2])}

/-- The largest smaller count on the list. -/
def V (m : ℕ) : ℕ := sSup ((fun l => smaller (ofRuns l)) '' list m)

/-- The value `V m` is attained, and all words on the list have `m` letters. -/
theorem listed {m : ℕ} (hm : 4096 ≤ m) :
    IsGreatest ((fun l => smaller (ofRuns l)) '' list m) (V m) ∧
      ∀ l ∈ list m, (ofRuns l).length = m := by
  sorry

/-- The value on the list is smaller than the true one by a factor that is exponentially close
to one. -/
theorem short_list {m : ℕ} (hm : 4096 ≤ m) :
    V m ≤ M m ∧ (M m : ℝ) ≤ (1 + m * (2 : ℝ) ^ (-((m/100 : ℕ) : ℤ))) * V m := by
  sorry

/-! ## Counting operations -/

/-- A computation: its value, the number of its operations on integers, and the largest number
of binary digits of an integer that it forms. -/
def Cost (α : Type) := α × ℕ × ℕ

namespace Cost
variable {α : Type}
def value (x : Cost α) : α := x.1
def ops (x : Cost α) : ℕ := x.2.1
def digits (x : Cost α) : ℕ := x.2.2

/-- Two computations one after the other. -/
instance : Monad Cost where
  pure a := (a, 0, 0)
  bind x f := ((f x.value).value, x.ops + (f x.value).ops, max x.digits (f x.value).digits)
end Cost

/-- One operation with the integer `n` as its result. -/
def integer (n : ℕ) : Cost ℕ := (n, 1, Nat.size n)

/-- The operations. A shift multiplies by a power of two, and `size` is the number of binary
digits. -/
def add (a b : ℕ) : Cost ℕ := integer (a + b)
def sub (a b : ℕ) : Cost ℕ := integer (a - b)
def shift (a k : ℕ) : Cost ℕ := integer (a * 2^k)
def half (a : ℕ) : Cost ℕ := integer (a / 2)
def size (a : ℕ) : Cost ℕ := integer (Nat.size a)
def compare (a b : ℕ) : Cost Bool := (decide (a ≤ b), 1, 0)

/-- The one with the larger first entry. -/
def better {α : Type} (p q : ℕ × α) : Cost (ℕ × α) := do
  if ← compare q.1 p.1 then pure p else pure q

/-- The smaller integer. -/
def least (a b : ℕ) : Cost ℕ := do
  if ← compare a b then pure a else pure b

/-! ## The program -/

/-- The two counts of the word `I^t U I^(s-t) U^r`, where `power = 2^s`. -/
def middle (r power s t : ℕ) : Cost (ℕ × ℕ) := do
  let x ← add s t
  let x ← add x 2
  let a ← shift x r
  let d ← sub s t
  let y ← shift 1 d
  let y ← add y power
  let b ← add y r
  pure (a, b)

/-- Bisection of the interval from `lo` to `hi` for the place where the first count passes the
second one. -/
def search (f : ℕ → Cost (ℕ × ℕ)) : ℕ → ℕ → ℕ → Cost (ℕ × ℕ)
  | 0, lo, hi => pure (lo, hi)
  | n + 1, lo, hi => do
    let c ← add lo hi
    let c ← half c
    let p ← f c
    if ← compare p.1 p.2 then search f n c hi else search f n lo c

/-- The best word on the list for one value of `s`: its smaller count and its runs. -/
def candidate (m s : ℕ) : Cost (ℕ × List ℕ) := do
  let r ← sub m s
  let power ← shift 1 s
  -- the first word
  let a ← add s 1
  let a ← shift a r
  let b ← add power r
  let v ← least a b
  let best := (v, [s, r])
  -- the two integers on either side of the crossing
  let r1 ← sub r 1
  let n ← size s
  let t ← search (middle r1 power s) n 1 s
  let p ← middle r1 power s t.1
  let v ← least p.1 p.2
  let d ← sub s t.1
  let best ← better best (v, [t.1, 1, d, r1])
  let p ← middle r1 power s t.2
  let v ← least p.1 p.2
  let d ← sub s t.2
  let best ← better best (v, [t.2, 1, d, r1])
  -- the last word
  let r2 ← sub r 2
  let x ← add s 7
  let a ← shift x r2
  let y ← shift power 1
  let b ← add y r2
  let v ← least a b
  let d ← sub s 1
  better best (v, [1, 2, d, r2])

/-- The best word on the whole list. -/
def shortest (m : ℕ) : Cost (ℕ × List ℕ) := do
  let l ← size m
  let x ← add m l
  let x ← sub x 2
  let s ← half x
  let s0 ← sub s 1
  let s2 ← add s 1
  let p0 ← candidate m s0
  let p1 ← candidate m s
  let p2 ← candidate m s2
  let p ← better p0 p1
  better p p2

/-- The program finds `V m` and the runs of a word with this value, with `O (log m)` operations
on integers of `O (m)` binary digits. -/
theorem program : ∃ C : ℝ, ∀ m : ℕ, 4096 ≤ m →
    (shortest m).value.1 = V m ∧ (shortest m).value.2 ∈ list m ∧
    smaller (ofRuns (shortest m).value.2) = V m ∧
    (shortest m).ops ≤ C * Real.log m ∧ (shortest m).digits ≤ C * m := by
  sorry

end FiniteMath.Verification.ProductShortList
