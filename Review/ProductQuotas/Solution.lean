module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.ProductQuotaProof.PolytopeWords
public import Review.ProductQuotaProof.QuotaProgram

@[expose] public section

/-! # Many cliques and many stable sets, or many vertices and many facets

Among the graphs with `m` vertices and at least `x` cliques, a program finds the largest number
of stable sets, then the largest number of cliques. It also counts the isomorphism classes of
graphs with these two numbers and gives a construction of one of them. The empty set is
included in both counts. The program is written with operations on integers that are counted.
The same answer solves the problem for vertices and facets of two-level polytopes. -/

noncomputable section
namespace FiniteMath.Verification.ProductQuotas

open Set Module

def cliques {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsClique S}.ncard

def stableSets {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := {S : Set (Fin m) | G.IsIndepSet S}.ncard

/-- The pair `P(m, x)`: at least `x` cliques, then as many stable sets as possible, then as many
cliques as possible. -/
def Best (m x : ℕ) (p : ℕ × ℕ) : Prop :=
  x ≤ p.1 ∧ (∃ G : SimpleGraph (Fin m), (cliques G, stableSets G) = p) ∧
    ∀ G : SimpleGraph (Fin m), x ≤ cliques G →
      stableSets G < p.2 ∨ stableSets G = p.2 ∧ cliques G ≤ p.1

/-- The number of isomorphism classes of graphs with a given pair of numbers. -/
def graphClasses (m : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((fun G : SimpleGraph (Fin m) => {H : SimpleGraph (Fin m) | Nonempty (G ≃g H)}) ''
    {G | (cliques G, stableSets G) = p}).ncard

/-! ## Words -/

/-- The letter `true`, or `U`, adds a vertex that is joined to all earlier ones, and `false`, or
`I`, a vertex without neighbours. This is the effect on the two counts. -/
def step (x : Bool) (p : ℕ × ℕ) : ℕ × ℕ := if x then (2*p.1, p.2+1) else (p.1+1, 2*p.2)

/-- A word acts from left to right. -/
def run (w : List Bool) (p : ℕ × ℕ) : ℕ × ℕ := w.foldl (fun p x => step x p) p

/-- The graph of a word. The later one of two vertices decides whether they are joined. -/
def graph (w : List Bool) : SimpleGraph (Fin w.length) where
  Adj i j := i ≠ j ∧ w[max i.val j.val]? = some true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem counts {m : ℕ} (G : SimpleGraph (Fin m)) : (cliques G, stableSets G) =
    (SignProjection.Front.cl G Finset.univ, SignProjection.Front.cl Gᶜ Finset.univ) :=
  Prod.ext (SignProjection.Front.cl_cliques G) (SignProjection.Front.cl_stable G)

theorem words (w : List Bool) : (cliques (graph w), stableSets (graph w)) = run w (1,1) := by
  have e : graph w = SignProjection.Front.placed (SignProjection.Quota.places w) w.length := by
    ext i j
    rw [SignProjection.Quota.placed_numbers]
    exact and_congr (not_congr Fin.ext_iff) Iff.rfl
  rw [counts, e, ← SignProjection.Quota.run_wordOf, SignProjection.Quota.wordOf_places]; rfl

private theorem best_front {m x : ℕ} {p : ℕ × ℕ} (h : Best m x p) :
    p ∈ SignProjection.Front.front m := by
  obtain ⟨le, ⟨G, rfl⟩, top⟩ := h
  obtain ⟨⟨a, b⟩, hq, low⟩ := SignProjection.Front.graph_below G
  rw [← counts] at low
  obtain ⟨w, hw, e⟩ := SignProjection.Quota.reach_word (SignProjection.Front.front_reach hq)
  rw [Fintype.card_fin] at hw
  subst hw
  have k := words w
  change _ = SignProjection.Quota.run w (1,1) at k
  rw [e] at k
  obtain ⟨k1, k2⟩ := Prod.ext_iff.1 k
  have l1 : cliques G ≤ a := low.1
  have l2 : stableSets G ≤ b := low.2
  simp only at k1 k2 le
  have := top (graph w) (by omega)
  rw [k1, k2] at this
  simp only at this
  have : (cliques G, stableSets G) = (a, b) := Prod.ext (by simp only; omega) (by simp only; omega)
  rw [this]
  simpa using hq

private theorem classes_eq {m : ℕ} {p : ℕ × ℕ} (h : p ∈ SignProjection.Front.front m) :
    graphClasses m p = SignProjection.Quota.wordCount m p := by
  rw [← SignProjection.Quota.class_count h, graphClasses]
  simp only [counts]

private theorem best_of {m x : ℕ} {a : SignProjection.Quota.Answer}
    (h : SignProjection.Quota.Correct m x a) : Best m x (a.1, a.2.1) := by
  refine ⟨h.enough, ?_, fun G hG => ?_⟩
  · have len := SignProjection.Quota.decode_length m a.2.2.2
    have l := h.letters
    revert len l
    generalize SignProjection.Quota.decode m a.2.2.2 = w
    rintro rfl l
    exact ⟨graph w, (words w).trans l⟩
  · obtain ⟨w, hw, l1, l2⟩ := SignProjection.Quota.graph_word G
    rw [Fintype.card_fin] at hw
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (counts G)
    simp only at e1 e2
    rw [← e1] at l1
    rw [← e2] at l2
    have := h.top w hw (hG.trans l1)
    unfold SignProjection.Quota.Before at this
    simp only at this ⊢
    omega

/-- The word with `k` letters and the given binary digits, the last letter being the last
digit. -/
def decode : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => decode k (n/2) ++ [decide (n % 2 = 1)]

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

/-- The operations. A shift multiplies by a power of two. -/
def add (a b : ℕ) : Cost ℕ := integer (a + b)
def sub (a b : ℕ) : Cost ℕ := integer (a - b)
def shift (a k : ℕ) : Cost ℕ := integer (a * 2^k)
def half (a : ℕ) : Cost ℕ := integer (a / 2)
def compare (a b : ℕ) : Cost Bool := (decide (a ≤ b), 1, 0)

/-! ## The program -/

/-- An answer `(c, s, n, w)`: the two numbers, the number of graphs up to isomorphism, and a
word, read as binary digits. -/
abbrev Answer := ℕ × ℕ × ℕ × ℕ

/-- `⌈x / 2^h⌉` for `h = 0, …, n`. -/
def halvings : ℕ → ℕ → Cost (List ℕ)
  | 0, x => pure [x]
  | n + 1, x => do
    let y ← add x 1
    let y ← half y
    let l ← halvings n y
    pure (x :: l)

/-- Reading a place in a list. -/
def look {α : Type} (l : List α) (i : ℕ) : Cost (Option α) := (l[i]?, 1, 0)

/-- The list of the values of `f` at `0, …, n - 1`. -/
def table {α : Type} (f : ℕ → Cost α) : ℕ → Cost (List α)
  | 0 => pure []
  | n + 1 => do
    let l ← table f n
    let a ← f n
    pure (l ++ [a])

def addUniversal : Option Answer → Cost (Option Answer)
  | none => pure none
  | some a => do
    let c ← shift a.1 1
    let s ← add a.2.1 1
    let w ← shift a.2.2.2 1
    let w ← add w 1
    pure (some ⟨c, s, a.2.2.1, w⟩)

def addIsolated : Option Answer → Cost (Option Answer)
  | none => pure none
  | some a => do
    let c ← add a.1 1
    let s ← shift a.2.1 1
    let w ← shift a.2.2.2 1
    pure (some ⟨c, s, a.2.2.1, w⟩)

/-- More stable sets are better, then more cliques. At a tie the numbers are added. -/
def choose : Option Answer → Option Answer → Cost (Option Answer)
  | none, b => pure b
  | some a, none => pure (some a)
  | some a, some b => do
    if ← compare a.2.1 b.2.1 then
      if ← compare b.2.1 a.2.1 then
        if ← compare a.1 b.1 then
          if ← compare b.1 a.1 then
            let n ← add a.2.2.1 b.2.2.1
            pure (some (a.1, a.2.1, n, a.2.2.2))
          else pure (some b)
        else pure (some a)
      else pure (some b)
    else pure (some a)

/-- One entry of the table for `k` vertices, from the table for `k - 1` vertices. -/
def entry (k : ℕ) (xs : List ℕ) (previous : List (List (Option Answer))) (h e : ℕ) :
    Cost (Option Answer) := do
  let y ← look xs h
  let x ← sub (y.getD 0) e
  let k1 ← add k 1
  if ← compare x k1 then
    let s ← shift 1 k
    pure (some ⟨k1, s, 1, 0⟩)
  else
    -- the last vertex is universal
    let h1 ← add h 1
    let z ← look xs h1
    let x ← add x 1
    let x ← half x
    let e1 ← sub (z.getD 0) x
    let row ← look previous h1
    let a ← look (row.getD []) e1
    let a ← addUniversal a.join
    -- the last vertex is isolated
    let e2 ← add e 1
    let row ← look previous h
    let b ← look (row.getD []) e2
    let b ← addIsolated b.join
    choose a b

/-- The tables for `0, …, k` vertices. Only the last one is kept. -/
def layers (m : ℕ) (xs : List ℕ) : ℕ → Cost (List (List (Option Answer)))
  | 0 => do
    let n ← add m 1
    table (fun h => table (entry 0 xs [] h) n) n
  | k + 1 => do
    let previous ← layers m xs k
    let n ← sub m k
    table (fun h => table (entry (k+1) xs previous h) n) n

/-- The best pair for graphs with `m` vertices and at least `x` cliques, the number of its
graphs and a word. -/
def quota (m x : ℕ) : Cost (Option Answer) := do
  let xs ← halvings m x
  let t ← layers m xs m
  let row ← look t 0
  let a ← look (row.getD []) 0
  pure a.join

private theorem bind_congr {α β : Type} {x : Cost α} {y : SignProjection.Quota.Cost α}
    {f : α → Cost β} {g : α → SignProjection.Quota.Cost β} (h : x = y) (h' : ∀ a, f a = g a) :
    (x >>= f : Cost β) = (y >>= g : SignProjection.Quota.Cost β) := by
  obtain rfl : f = g := funext h'
  subst h
  rfl

private theorem halvings_eq : ∀ n x, halvings n x = SignProjection.Quota.halvings n x
  | 0, _ => rfl
  | n + 1, x => bind_congr rfl fun _ => bind_congr rfl fun y =>
      bind_congr (halvings_eq n y) fun _ => rfl

private theorem table_eq {α : Type} {f : ℕ → Cost α} {g : ℕ → SignProjection.Quota.Cost α}
    (h : ∀ i, f i = g i) : ∀ n, table f n = SignProjection.Quota.table g n
  | 0 => rfl
  | n + 1 => bind_congr (table_eq h n) fun _ => bind_congr (h n) fun _ => rfl

private theorem universal_eq (a : Option Answer) :
    addUniversal a = SignProjection.Quota.addUniversal a := by
  cases a with
  | none => rfl
  | some a => exact bind_congr rfl fun _ => bind_congr rfl fun _ => bind_congr rfl fun _ =>
      bind_congr rfl fun _ => rfl

private theorem isolated_eq (a : Option Answer) :
    addIsolated a = SignProjection.Quota.addIsolated a := by
  cases a with
  | none => rfl
  | some a => exact bind_congr rfl fun _ => bind_congr rfl fun _ => bind_congr rfl fun _ => rfl

private theorem ite_congr' {α : Type} {b : Bool} {x y : Cost α}
    {x' y' : SignProjection.Quota.Cost α} (h : x = x') (h' : y = y') :
    (if b = true then x else y : Cost α) =
      (if b = true then x' else y' : SignProjection.Quota.Cost α) := by
  cases b
  · exact h'
  · exact h

private theorem choose_eq (a b : Option Answer) :
    choose a b = SignProjection.Quota.choose a b := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      exact bind_congr rfl fun _ => ite_congr' (bind_congr rfl fun _ => ite_congr'
        (bind_congr rfl fun _ => ite_congr' (bind_congr rfl fun _ => ite_congr'
          (bind_congr rfl fun _ => rfl) rfl) rfl) rfl) rfl

private theorem entry_eq (k : ℕ) (xs : List ℕ) (previous : List (List (Option Answer)))
    (h e : ℕ) : entry k xs previous h e = SignProjection.Quota.entry k xs previous h e := by
  unfold entry
  exact bind_congr rfl fun _ => bind_congr rfl fun _ => bind_congr rfl fun _ =>
    bind_congr rfl fun _ => ite_congr' (bind_congr rfl fun _ => rfl)
      (bind_congr rfl fun _ => bind_congr rfl fun _ => bind_congr rfl fun _ =>
        bind_congr rfl fun _ => bind_congr rfl fun _ => bind_congr rfl fun _ =>
        bind_congr rfl fun _ => bind_congr (universal_eq _) fun _ => bind_congr rfl fun _ =>
        bind_congr rfl fun _ => bind_congr rfl fun _ => bind_congr (isolated_eq _) fun _ =>
        choose_eq _ _)

private theorem layers_eq (m : ℕ) (xs : List ℕ) :
    ∀ k, layers m xs k = SignProjection.Quota.layers m xs k
  | 0 => bind_congr rfl fun n => table_eq (fun h => table_eq (entry_eq 0 xs [] h) n) n
  | k + 1 => bind_congr (layers_eq m xs k) fun previous => bind_congr rfl fun n =>
      table_eq (fun h => table_eq (entry_eq (k+1) xs previous h) n) n

private theorem quota_eq (m x : ℕ) : quota m x = SignProjection.Quota.quota m x := by
  unfold quota
  exact bind_congr (halvings_eq m x) fun xs => bind_congr (layers_eq m xs m) fun _ =>
    bind_congr rfl fun _ => bind_congr rfl fun _ => rfl

private theorem decode_eq : ∀ k n, decode k n = SignProjection.Quota.decode k n
  | 0, _ => rfl
  | k + 1, n => by rw [decode, decode_eq k]; rfl

/-- The program finds the best pair, the number of isomorphism classes at this pair and one word,
with `O ((m+1)^3)` operations on integers of `O (m+1)` binary digits. -/
theorem program : ∃ C : ℕ, ∀ m x : ℕ, x ≤ 2^m →
    (∃ c s n w : ℕ, (quota m x).value = some (c, s, n, w) ∧ Best m x (c, s) ∧
      n = graphClasses m (c, s) ∧ (decode m w).length = m ∧ run (decode m w) (1,1) = (c, s)) ∧
    (quota m x).ops ≤ C * (m+1)^3 ∧ (quota m x).digits ≤ C * (m+1) := by
  refine ⟨32, fun m x hx => ⟨?_, ?_, ?_⟩⟩
  · have v : (quota m x).value = SignProjection.Quota.best m x := by
      rw [quota_eq]; exact SignProjection.Quota.value_quota m x
    obtain ⟨ok, no⟩ := SignProjection.Quota.best_correct m x
    cases e : SignProjection.Quota.best m x with
    | none => have := no e; omega
    | some a =>
      have c := ok a e
      refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, by rw [v, e], best_of c, ?_, ?_, ?_⟩
      · rw [c.number, classes_eq c.front]
      · rw [decode_eq]; exact SignProjection.Quota.decode_length _ _
      · rw [decode_eq]; exact c.letters
  · rw [quota_eq]; exact SignProjection.Quota.ops_quota m x
  · rw [quota_eq]
    refine (SignProjection.Quota.digits_quota hx).trans ?_
    omega

/-- For larger `x` there is no graph. -/
theorem missing {m x : ℕ} (h : 2^m < x) :
    (quota m x).value = none ∧ ∀ G : SimpleGraph (Fin m), cliques G < x := by
  constructor
  · rw [quota_eq]
    refine (SignProjection.Quota.value_quota m x).trans ?_
    cases e : SignProjection.Quota.best m x with
    | none => rfl
    | some a =>
      have c := (SignProjection.Quota.best_correct m x).1 a e
      have r := (SignProjection.Quota.fst_le (SignProjection.Quota.decode m a.2.2.2) (1,1))
      obtain ⟨v, hv, ev⟩ := SignProjection.Quota.normalize_word
        (w := (SignProjection.Quota.decode m a.2.2.2).map not) (k := m) (by simp)
      have s := (SignProjection.Quota.stable_le hv).1
      rw [ev, show ((1,1) : ℕ × ℕ) = (1,1).swap from rfl, SignProjection.Quota.run_swap,
        c.letters] at s
      have := c.enough
      have s : a.1 ≤ 2^m := s
      omega
  · intro G
    refine lt_of_le_of_lt ?_ h
    have := Set.ncard_le_card {S : Set (Fin m) | G.IsClique S}
    rwa [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin] at this

/-! ## Two-level polytopes -/

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- A full-dimensional polytope: the hull of finitely many points that affinely span. -/
def Body (K : Set (Space d)) : Prop :=
  (∃ S : Finset (Space d), K = convexHull ℝ (S : Set (Space d))) ∧ affineSpan ℝ K = ⊤

def vertices (K : Set (Space d)) : Set (Space d) := K.extremePoints ℝ

/-- A nonempty intersection with a supporting hyperplane, of dimension `d - 1`. -/
def Facet (K F : Set (Space d)) : Prop :=
  F.Nonempty ∧ (∃ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) ∧ F = {x ∈ K | a ⬝ᵥ x = b}) ∧
    finrank ℝ (vectorSpan ℝ F) + 1 = d

def facets (K : Set (Space d)) : Set (Set (Space d)) := {F | Facet K F}

/-- Whenever a hyperplane cuts out a facet, all vertices lie on it or on one
parallel hyperplane. -/
def TwoLevel (K : Set (Space d)) : Prop :=
  Body K ∧ ∀ (a : Space d) (b : ℝ), (∀ x ∈ K, a ⬝ᵥ x ≤ b) → Facet K {x ∈ K | a ⬝ᵥ x = b} →
    ∃ c, ∀ x ∈ vertices K, a ⬝ᵥ x = b ∨ a ⬝ᵥ x = c

def AffineEquivalent (K L : Set (Space d)) : Prop := ∃ e : Space d ≃ᵃ[ℝ] Space d, e '' K = L

/-- The point `(x, t)` in one more dimension. -/
def extend (x : Space d) (t : ℝ) : Space (d+1) := Fin.snoc (α := fun _ => ℝ) x t

/-- The product `Q × [-1, 1]`. -/
def prismOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  {z | ∃ x ∈ Q, ∃ t ∈ Icc (-1 : ℝ) 1, z = extend x t}

/-- The convex hull of `Q × {0}` and `{0} × [-1, 1]`. -/
def bipyramidOver (Q : Set (Space d)) : Set (Space (d+1)) :=
  convexHull ℝ ({z | ∃ x ∈ Q, z = extend x 0} ∪ {z | ∃ t ∈ Icc (-1 : ℝ) 1, z = extend 0 t})

/-- The polytopes of a word: `U` is a prism and `I` a bipyramid. -/
inductive Built : List Bool → {d : ℕ} → Set (Space d) → Prop
  | segment : Built [] (d := 1) {x | x 0 ∈ Icc (-1 : ℝ) 1}
  | prism {w : List Bool} {d : ℕ} {Q : Set (Space d)} :
      Built w Q → Built (w ++ [true]) (prismOver Q)
  | bipyramid {w : List Bool} {d : ℕ} {Q : Set (Space d)} :
      Built w Q → Built (w ++ [false]) (bipyramidOver Q)

private theorem Built.hanner {w : List Bool} {Q : Set (Space d)} (h : Built w Q) :
    SignProjection.Front.Hanner Q := by
  induction h with
  | segment => exact .segment
  | prism _ ih => exact .prism ih
  | bipyramid _ ih => exact .bipyramid ih

private theorem of_hanner {Q : Set (Space d)} (h : SignProjection.Front.Hanner Q) :
    ∃ w : List Bool, w.length + 1 = d ∧ Built w Q := by
  induction h with
  | segment => exact ⟨[], rfl, .segment⟩
  | prism _ ih =>
    obtain ⟨w, rfl, b⟩ := ih
    exact ⟨w ++ [true], by simp, b.prism⟩
  | bipyramid _ ih =>
    obtain ⟨w, rfl, b⟩ := ih
    exact ⟨w ++ [false], by simp, b.bipyramid⟩

private theorem two_steps' {w : List Bool} {Q : Set (Space d)} (h : Built w Q) :
    (TwoLevel (prismOver Q) ∧ (vertices (prismOver Q)).ncard = 2*(vertices Q).ncard ∧
      (facets (prismOver Q)).ncard = (facets Q).ncard+2) ∧
    (TwoLevel (bipyramidOver Q) ∧ (vertices (bipyramidOver Q)).ncard = (vertices Q).ncard+2 ∧
      (facets (bipyramidOver Q)).ncard = 2*(facets Q).ncard) := by
  obtain ⟨pos, two, sym⟩ := h.hanner.twoLevel
  obtain ⟨⟨a, -, b, c⟩, ⟨a', -, b', c'⟩⟩ := SignProjection.Front.two_steps two pos sym
  exact ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩

private theorem built_counts {w : List Bool} {Q : Set (Space d)} (h : Built w Q) :
    (vertices Q).ncard = 2 * (run w (1,1)).1 ∧ (facets Q).ncard = 2 * (run w (1,1)).2 := by
  induction h with
  | segment => exact ⟨SignProjection.Front.segment_twoLevel.2.2.1,
      SignProjection.Front.segment_twoLevel.2.2.2⟩
  | @prism w d Q hQ ih =>
    obtain ⟨h1, h2⟩ := two_steps' hQ
    have r : run (w ++ [true]) (1,1) = step true (run w (1,1)) :=
      SignProjection.Quota.run_snoc w true (1,1)
    rw [r]
    exact ⟨by rw [h1.2.1, ih.1]; rfl, by rw [h1.2.2, ih.2]; rfl⟩
  | @bipyramid w d Q hQ ih =>
    obtain ⟨h1, h2⟩ := two_steps' hQ
    have r : run (w ++ [false]) (1,1) = step false (run w (1,1)) :=
      SignProjection.Quota.run_snoc w false (1,1)
    rw [r]
    exact ⟨by rw [h2.2.1, ih.1]; rfl, by rw [h2.2.2, ih.2]; rfl⟩

/-- Every word has a two-level polytope, with twice the numbers of the word. -/
theorem built (w : List Bool) : ∃ Q : Set (Space (w.length+1)), Built w Q ∧ TwoLevel Q ∧
    (vertices Q).ncard = 2 * (run w (1,1)).1 ∧ (facets Q).ncard = 2 * (run w (1,1)).2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨_, .segment, SignProjection.Front.segment_twoLevel.1,
      SignProjection.Front.segment_twoLevel.2.2.1, SignProjection.Front.segment_twoLevel.2.2.2⟩
  | append_singleton w x ih =>
    obtain ⟨Q, hQ, two, v, f⟩ := ih
    obtain ⟨h1, h2⟩ := two_steps' hQ
    rw [show (w ++ [x]).length = w.length + 1 by simp]
    have r : run (w ++ [x]) (1,1) = step x (run w (1,1)) :=
      SignProjection.Quota.run_snoc w x (1,1)
    rw [r]
    cases x
    · exact ⟨_, hQ.bipyramid, h2.1, by rw [h2.2.1, v]; rfl, by rw [h2.2.2, f]; rfl⟩
    · exact ⟨_, hQ.prism, h1.1, by rw [h1.2.1, v]; rfl, by rw [h1.2.2, f]; rfl⟩

/-- The number of affine classes of two-level polytopes with given numbers of vertices and
facets. -/
def polytopeClasses (d : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((fun K : Set (Space d) => {L : Set (Space d) | AffineEquivalent K L}) ''
    {K | TwoLevel K ∧ ((vertices K).ncard, (facets K).ncard) = p}).ncard

/-- For two-level polytopes of dimension `m + 1` with at least `v` vertices, the largest number
of facets and then the largest number of vertices are twice the best pair for `⌈v / 2⌉`. The
number of affine classes with these numbers is the number of isomorphism classes of graphs, and
every one of them has a polytope that is built from a word. -/
theorem polytopes {m v c s : ℕ} (h : Best m ((v+1)/2) (c, s)) :
    v ≤ 2*c ∧
    (∃ K : Set (Space (m+1)), TwoLevel K ∧ (vertices K).ncard = 2*c ∧ (facets K).ncard = 2*s) ∧
    (∀ K : Set (Space (m+1)), TwoLevel K → v ≤ (vertices K).ncard →
      (facets K).ncard < 2*s ∨ (facets K).ncard = 2*s ∧ (vertices K).ncard ≤ 2*c) ∧
    polytopeClasses (m+1) (2*c, 2*s) = graphClasses m (c, s) ∧
    ∀ K : Set (Space (m+1)), TwoLevel K → (vertices K).ncard = 2*c → (facets K).ncard = 2*s →
      ∃ (w : List Bool) (Q : Set (Space (m+1))), w.length = m ∧ run w (1,1) = (c, s) ∧
        Built w Q ∧ AffineEquivalent K Q := by
  have hf := best_front h
  obtain ⟨le, -, top⟩ := h
  simp only at le top
  have last : ∀ K : Set (Space (m+1)), TwoLevel K → (vertices K).ncard = 2*c →
      (facets K).ncard = 2*s → ∃ (w : List Bool) (Q : Set (Space (m+1))), w.length = m ∧
        run w (1,1) = (c, s) ∧ Built w Q ∧ AffineEquivalent K Q := by
    intro K two hv hs
    obtain ⟨Q, hQ, e⟩ := SignProjection.Front.extremal (by omega) two (d := m+1) hf hv hs
    obtain ⟨w, len, b⟩ := of_hanner hQ
    obtain ⟨cv, cf⟩ := e.counts
    obtain ⟨bv, bf⟩ := built_counts b
    change (vertices Q).ncard = (vertices K).ncard at cv
    change (facets Q).ncard = (facets K).ncard at cf
    exact ⟨w, Q, by omega, Prod.ext (by simp only; omega) (by simp only; omega), b, e⟩
  refine ⟨by omega, ?_, fun K two hv => ?_, ?_, last⟩
  · obtain ⟨Q, -, two, v, f⟩ := SignProjection.Front.front_hanner (d := m+1) (by omega) hf
    exact ⟨Q, two, v, f⟩
  · obtain ⟨a, b, hab, va, fb⟩ := SignProjection.Front.polytope_below two (by omega)
    change (a, b) ∈ SignProjection.Front.front m at hab
    change (vertices K).ncard ≤ 2*a at va
    change (facets K).ncard ≤ 2*b at fb
    obtain ⟨w, hw, e⟩ := SignProjection.Quota.reach_word (SignProjection.Front.front_reach hab)
    subst hw
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 ((words w).trans e)
    simp only at k1 k2
    have := top (graph w) (by omega)
    omega
  · rw [classes_eq hf, ← SignProjection.Quota.polytope_count hf, polytopeClasses]
    congr 2
    ext K
    simp only [mem_ofPred_eq, Prod.mk.injEq]
    rfl

end FiniteMath.Verification.ProductQuotas
