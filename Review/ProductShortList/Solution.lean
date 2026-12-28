module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.List
public import Review.ProductQuotaProof.ShortFinal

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
  obtain ⟨G, -, a, b⟩ := SignProjection.Quota.word_graph w
  exact ⟨G, Prod.ext ((SignProjection.Front.cl_cliques G).trans a)
    ((SignProjection.Front.cl_stable G).trans b)⟩

/-! ## The list -/

def x (m : ℕ) : ℝ := (m + Real.logb 2 (m/2)) / 2

/-- The runs of the words `I^s U^r`, `I^t U I^(s-t) U^(r-1)` with `1 ≤ t ≤ s`, and
`I U^2 I^(s-1) U^(r-2)`, for `r = m - s` and the three integers `s` next to `⌊x m⌋`. -/
def list (m : ℕ) : Set (List ℕ) :=
  {l | ∃ s : ℕ, ((s : ℤ) = ⌊x m⌋ - 1 ∨ (s : ℤ) = ⌊x m⌋ ∨ (s : ℤ) = ⌊x m⌋ + 1) ∧
    (l = [s, m-s] ∨ (∃ t, 1 ≤ t ∧ t ≤ s ∧ l = [t, 1, s-t, m-s-1]) ∨ l = [1, 2, s-1, m-s-2])}

/-- The largest smaller count on the list. -/
def V (m : ℕ) : ℕ := sSup ((fun l => smaller (ofRuns l)) '' list m)

private theorem x_eq (m : ℕ) : x m = SignProjection.Quota.centre m := rfl

private theorem ofRuns_eq : ∀ l, ofRuns l = SignProjection.Quota.ofRuns l
  | [] => rfl
  | [_] => rfl
  | i :: u :: l => by
    have := ofRuns_eq l
    simp only [ofRuns, SignProjection.Quota.ofRuns, this]

private theorem smaller_eq (w : List Bool) : smaller w = SignProjection.Quota.smaller w := rfl

private theorem mem_list {m : ℕ} (hm : 4096 ≤ m) (l : List ℕ) : l ∈ list m ↔
    ∃ s, SignProjection.Quota.Near m s ∧ (l = [s, m-s] ∨
      (∃ t, 1 ≤ t ∧ t ≤ s ∧ l = [t, 1, s-t, m-s-1]) ∨ l = [1, 2, s-1, m-s-2]) := by
  have b := SignProjection.Quota.base_bounds hm
  refine exists_congr fun s => and_congr ?_ Iff.rfl
  rw [x_eq, SignProjection.Quota.floor_centre (by omega)]
  unfold SignProjection.Quota.Near
  omega

private theorem list_words {m : ℕ} (hm : 4096 ≤ m) {l : List ℕ} (h : l ∈ list m) :
    ∃ s, SignProjection.Quota.Near m s ∧ SignProjection.Quota.Listed m s (ofRuns l) := by
  have b := SignProjection.Quota.base_bounds hm
  obtain ⟨s, n, h⟩ := (mem_list hm l).1 h
  refine ⟨s, n, (SignProjection.Quota.listed_iff (by unfold SignProjection.Quota.Near at n; omega)
    _).2 ?_⟩
  rw [ofRuns_eq]
  rcases h with rfl | ⟨t, a, b, rfl⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨t, a, b, rfl⟩)
  · exact Or.inr (Or.inr rfl)

private theorem words_list {m s : ℕ} (hm : 4096 ≤ m) (n : SignProjection.Quota.Near m s)
    {w : List Bool} (h : SignProjection.Quota.Listed m s w) : ∃ l ∈ list m, ofRuns l = w := by
  have b := SignProjection.Quota.base_bounds hm
  rcases (SignProjection.Quota.listed_iff (by unfold SignProjection.Quota.Near at n; omega) w).1 h
    with rfl | ⟨t, a, b, rfl⟩ | rfl
  · exact ⟨_, (mem_list hm _).2 ⟨s, n, Or.inl rfl⟩, ofRuns_eq _⟩
  · exact ⟨_, (mem_list hm _).2 ⟨s, n, Or.inr (Or.inl ⟨t, a, b, rfl⟩)⟩, ofRuns_eq _⟩
  · exact ⟨_, (mem_list hm _).2 ⟨s, n, Or.inr (Or.inr rfl)⟩, ofRuns_eq _⟩

private theorem greatest {m : ℕ} (hm : 4096 ≤ m) :
    IsGreatest ((fun l => smaller (ofRuns l)) '' list m)
      (SignProjection.Quota.shortest m).value.1 ∧ ∀ l ∈ list m, (ofRuns l).length = m := by
  have b := SignProjection.Quota.base_bounds hm
  obtain ⟨⟨s, n, h⟩, e, top⟩ := SignProjection.Quota.value_shortest hm
  refine ⟨⟨?_, ?_⟩, fun l hl => ?_⟩
  · obtain ⟨l, hl, el⟩ := words_list hm n h
    exact ⟨l, hl, by change smaller (ofRuns l) = _; rw [el, e]; rfl⟩
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨s, n, h⟩ := list_words hm hl
    exact top s _ n h
  · obtain ⟨s, n, h⟩ := list_words hm hl
    unfold SignProjection.Quota.Near at n
    exact SignProjection.Quota.listed_length (by omega) (by omega) h

/-- The value `V m` is attained, and all words on the list have `m` letters. -/
theorem listed {m : ℕ} (hm : 4096 ≤ m) :
    IsGreatest ((fun l => smaller (ofRuns l)) '' list m) (V m) ∧
      ∀ l ∈ list m, (ofRuns l).length = m := by
  obtain ⟨g, len⟩ := greatest hm
  refine ⟨?_, len⟩
  rw [V, g.csSup_eq]; exact g

private theorem best (m : ℕ) : SignProjection.Quota.Best m (M m) := by
  obtain ⟨w, len, max⟩ := Set.exists_max_image {w : List Bool | w.length = m}
    (fun w => min (run w (1,1)).1 (run w (1,1)).2) (List.finite_length_eq Bool m)
    ⟨List.replicate m false, by simp⟩
  have g : IsGreatest {n | ∃ G : SimpleGraph (Fin m), n = min (cliques G) (stableSets G)}
      (min (run w (1,1)).1 (run w (1,1)).2) := by
    constructor
    · have len' : w.length = m := len
      subst len'
      obtain ⟨G, h⟩ := words w
      exact ⟨G, by rw [← h]⟩
    · rintro _ ⟨G, rfl⟩
      obtain ⟨v, lv, a, b⟩ := SignProjection.Quota.graph_word G
      rw [← SignProjection.Front.cl_cliques] at a
      rw [← SignProjection.Front.cl_stable] at b
      exact (min_le_min a b).trans (max v (lv.trans (Fintype.card_fin m)))
  rw [M, g.csSup_eq]
  exact ⟨max, w, len, rfl⟩

/-- The value on the list is smaller than the true one by a factor that is exponentially close
to one. -/
theorem short_list {m : ℕ} (hm : 4096 ≤ m) :
    V m ≤ M m ∧ (M m : ℝ) ≤ (1 + m * (2 : ℝ) ^ (-((m/100 : ℕ) : ℤ))) * V m := by
  obtain ⟨⟨⟨l, hl, el⟩, top⟩, len⟩ := listed hm
  have best := best m
  constructor
  · rw [← el]
    exact best.1 _ (len l hl)
  · obtain ⟨s, w, n, h, -, le⟩ := SignProjection.Quota.short_near hm best
    obtain ⟨l', hl', rfl⟩ := words_list hm n h
    have : smaller (ofRuns l') ≤ V m := top ⟨l', hl', rfl⟩
    have e : (m : ℝ) * (2 : ℝ) ^ (-((m/100 : ℕ) : ℤ)) = m / 2^(m/100) := by
      rw [zpow_neg, zpow_natCast]; rfl
    rw [e]
    refine le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast this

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

private theorem bind_congr {α β : Type} {x : Cost α} {y : SignProjection.Quota.Cost α}
    {f : α → Cost β} {g : α → SignProjection.Quota.Cost β} (h : x = y) (h' : ∀ a, f a = g a) :
    (x >>= f : Cost β) = (y >>= g : SignProjection.Quota.Cost β) := by
  obtain rfl : f = g := funext h'
  subst h
  rfl

private theorem search_eq (f : ℕ → Cost (ℕ × ℕ)) : ∀ n lo hi,
    search f n lo hi = SignProjection.Quota.search f n lo hi
  | 0, _, _ => rfl
  | n + 1, lo, hi => by
    refine bind_congr rfl fun a => bind_congr rfl fun c => bind_congr rfl fun p =>
      bind_congr rfl fun b => ?_
    cases b
    · exact search_eq f n lo c
    · exact search_eq f n c hi

private theorem candidate_eq (m s : ℕ) : candidate m s = SignProjection.Quota.candidate m s := by
  unfold candidate
  refine bind_congr rfl fun r => bind_congr rfl fun power => bind_congr rfl fun a =>
    bind_congr rfl fun a => bind_congr rfl fun b => bind_congr rfl fun v =>
    bind_congr rfl fun r1 => bind_congr rfl fun n => bind_congr (search_eq _ _ _ _) fun t =>
    bind_congr rfl fun p => bind_congr rfl fun v => bind_congr rfl fun d =>
    bind_congr rfl fun best => bind_congr rfl fun p => bind_congr rfl fun v =>
    bind_congr rfl fun d => bind_congr rfl fun best => bind_congr rfl fun r2 =>
    bind_congr rfl fun x => bind_congr rfl fun a => bind_congr rfl fun y =>
    bind_congr rfl fun b => bind_congr rfl fun v => bind_congr rfl fun d => rfl

private theorem shortest_eq (m : ℕ) : shortest m = SignProjection.Quota.shortest m := by
  unfold shortest
  exact bind_congr rfl fun l => bind_congr rfl fun x => bind_congr rfl fun x =>
    bind_congr rfl fun s => bind_congr rfl fun s0 => bind_congr rfl fun s2 =>
    bind_congr (candidate_eq _ _) fun p0 => bind_congr (candidate_eq _ _) fun p1 =>
    bind_congr (candidate_eq _ _) fun p2 => bind_congr rfl fun p => rfl

/-- The program finds `V m` and the runs of a word with this value, with `O (log m)` operations
on integers of `O (m)` binary digits. -/
theorem program : ∃ C : ℝ, ∀ m : ℕ, 4096 ≤ m →
    (shortest m).value.1 = V m ∧ (shortest m).value.2 ∈ list m ∧
    smaller (ofRuns (shortest m).value.2) = V m ∧
    (shortest m).ops ≤ C * Real.log m ∧ (shortest m).digits ≤ C * m := by
  refine ⟨260, fun m hm => ?_⟩
  obtain ⟨g, -⟩ := greatest hm
  obtain ⟨⟨s, n, h⟩, e, top⟩ := SignProjection.Quota.value_shortest hm
  have v : V m = (SignProjection.Quota.shortest m).value.1 := by rw [V, g.csSup_eq]
  have b := SignProjection.Quota.base_bounds hm
  rw [shortest_eq]
  refine ⟨v.symm, SignProjection.Quota.runs_listed hm |> fun ⟨s, n, h⟩ =>
    (mem_list hm _).2 ⟨s, n, h⟩, ?_, ?_, ?_⟩
  · rw [ofRuns_eq, v, e]; rfl
  · have o := SignProjection.Quota.ops_shortest m
    obtain ⟨l1, l2⟩ := SignProjection.Quota.log_size hm
    have o' : ((SignProjection.Quota.shortest m).ops : ℝ) ≤ 30 * Nat.size m + 200 := by
      exact_mod_cast o
    change ((SignProjection.Quota.shortest m).ops : ℝ) ≤ _
    linarith
  · have d := SignProjection.Quota.digits_shortest hm
    have d' : ((SignProjection.Quota.shortest m).digits : ℝ) ≤ 2 * m := by exact_mod_cast d
    change ((SignProjection.Quota.shortest m).digits : ℝ) ≤ _
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith

end FiniteMath.Verification.ProductShortList
