module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.ProductParityGraphsProof.Coordinates

@[expose] public section

/-! # The two graphs of a table at a maximal pair

A zero-one table of real rank `m` without repeated rows or columns, whose sizes are one of the
maximal pairs `F_m`, is written modulo two as `x ⬝ y` with labels `x` of the rows and `y` of the
columns in `F^m`, where `F` is the field with two elements. Each side has a graph on the
coordinates. The statements describe the two graphs, show that their isomorphism types do not
depend on the labels, and cut the table at an isolated vertex. -/

noncomputable section
namespace FiniteMath.Verification.ProductParityGraphs

open Module

abbrev F := ZMod 2

variable {m : ℕ} {A I J V W : Type}

/-- The sets `F_m`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. Pairs of numbers are compared in
both entries. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- A zero-one table of rank `m` with distinct rows and distinct columns, whose sizes are in
`F_m`. -/
structure Extreme [Fintype I] [Fintype J] (M : Matrix I J ℝ) (m : ℕ) : Prop where
  bits : ∀ i j, M i j = 0 ∨ M i j = 1
  rows : Function.Injective M.row
  cols : Function.Injective M.col
  rank : M.rank = m
  sizes : (Fintype.card I, Fintype.card J) ∈ front m

def parity (M : Matrix I J ℝ) : Matrix I J F :=
  Matrix.of fun i j => if M i j = 0 then 0 else 1

/-! ## Standard sets and graphs -/

/-- The colexicographic order of two sets of the same size. The largest of the elements that
lie in just one of them lies in `J`. -/
def ColexLess (I J : Finset (Fin m)) : Prop := ∃ j ∈ J, j ∉ I ∧ ∀ i ∈ symmDiff I J, i ≤ j

/-- Smaller sets come first, and sets of the same size are in the order `r`. -/
def Before (r : Finset (Fin m) → Finset (Fin m) → Prop) (I J : Finset (Fin m)) : Prop :=
  I.card < J.card ∨ I.card = J.card ∧ r I J

/-- The product of the coordinates with index in `I`, as a function of the label. -/
def product (z : A → Fin m → F) (I : Finset (Fin m)) (a : A) : F := ∏ i ∈ I, z a i

/-- The product is not a linear combination of the products of the sets before `I`. -/
def Standard (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : A → Fin m → F)
    (I : Finset (Fin m)) : Prop :=
  product z I ∉ Submodule.span F (product z '' {J | Before r J I})

/-- The edges are the standard sets with two elements. -/
def graph (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : A → Fin m → F) :
    SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ Standard r z {i, j}
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of the rows, for the colexicographic order. -/
def rowGraph (x : I → Fin m → F) : SimpleGraph (Fin m) := graph ColexLess x

/-- The graph of the columns, for the reverse order. -/
def colGraph (y : J → Fin m → F) : SimpleGraph (Fin m) := graph (Function.swap ColexLess) y

/-- Labels of the rows and columns in `F^m` with the entries modulo two as products. -/
def Labels (M : Matrix I J ℝ) (x : I → Fin m → F) (y : J → Fin m → F) : Prop :=
  ∀ i j, parity M i j = x i ⬝ᵥ y j

/-- The vertices can be added one at a time, in the order `e`, such that each one is adjacent
to all earlier vertices or to none of them. -/
def Threshold [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (e : V ≃ Fin (Fintype.card V)) (U : Set (Fin (Fintype.card V))),
    ∀ v w, e v < e w → (G.Adj v w ↔ e w ∈ U)

/-- The number of cliques with `k` vertices. -/
def cliqueNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {C : Finset V | G.IsClique ↑C ∧ C.card = k}.ncard

/-- The dimension of the space of functions on the labels that are given by polynomials of
degree at most `k`. The products of at most `k` different coordinates span it, since the
square of a coordinate is the coordinate. -/
def degreeDim (z : A → Fin m → F) (k : ℕ) : ℕ :=
  finrank F (Submodule.span F (product z '' {I | I.card ≤ k}))

def IsolatedVertex (G : SimpleGraph V) (v : V) : Prop := ∀ w, ¬ G.Adj v w

variable [Fintype I] [Fintype J] {M : Matrix I J ℝ}

open SignProjection.Front (Sums sums_colex)
open SignProjection.Front.Parity (Coordinates Frame Separates monomial StandardTwo)

omit [Fintype I] [Fintype J] in
private theorem front_same : ∀ m, front m = SignProjection.Front.front m
  | 0 => rfl
  | m + 1 => by simp only [front, SignProjection.Front.front, front_same m]

private theorem extreme (e : Extreme M m) : SignProjection.Front.Parity.Extreme M m :=
  ⟨e.bits, e.rows, e.cols, e.rank, by rw [← front_same]; exact e.sizes⟩

omit [Fintype I] [Fintype J] in
private theorem product_eq (z : A → Fin m → F) : product z = monomial fun i a => z a i := by
  funext S a
  rw [product, monomial, Finset.prod_apply]

omit [Fintype I] [Fintype J] in
private theorem standard_iff {r : Finset (Fin m) → Finset (Fin m) → Prop} {z : A → Fin m → F}
    {S : Finset (Fin m)} : Standard r z S ↔ StandardTwo r (fun i a => z a i) S := by
  rw [Standard, StandardTwo, product_eq]; rfl

omit [Fintype I] [Fintype J] in
private theorem graph_same {r : Finset (Fin m) → Finset (Fin m) → Prop} {w : Fin m → ℤ}
    (s : Sums r w) (z : A → Fin m → F) :
    graph r z = SignProjection.Front.Parity.graph w fun i a => z a i := by
  ext i j
  constructor
  · rintro ⟨ne, h⟩
    exact (SignProjection.Front.Parity.two_graph s ne).1 (standard_iff.1 h)
  · intro h
    exact ⟨h.1, standard_iff.2 ((SignProjection.Front.Parity.two_graph s h.1).2 h)⟩

omit [Fintype I] in
private theorem row_same (x : I → Fin m → F) :
    rowGraph x = SignProjection.Front.Parity.graph (SignProjection.Front.colex m)
      fun i a => x a i := graph_same sums_colex x

omit [Fintype J] in
private theorem col_same (y : J → Fin m → F) :
    colGraph y = SignProjection.Front.Parity.graph (-SignProjection.Front.colex m)
      fun i a => y a i := graph_same sums_colex.swap y

private theorem coordinates (e : Extreme M m) {x : I → Fin m → F} {y : J → Fin m → F}
    (h : Labels M x y) : Coordinates M (fun k i => x i k) fun k j => y j k :=
  ⟨extreme e, fun i j => h i j⟩

omit [Fintype I] [Fintype J] in
private theorem degrees {X : Type} [Fintype X] {z : X → Fin m → F} {w : Fin m → ℤ}
    (sep : Separates fun k a => z a k)
    (e : Fintype.card X =
      SignProjection.Front.cl (SignProjection.Front.Parity.graph w fun k a => z a k) Finset.univ)
    (k : ℕ) :
    cliqueNumber (SignProjection.Front.Parity.graph w fun k a => z a k) (k+1) + degreeDim z k =
      degreeDim z (k+1) := by
  rw [degreeDim, degreeDim, product_eq, ← SignProjection.Front.Parity.two_degree sep e,
    ← SignProjection.Front.Parity.two_degree sep e, cliqueNumber, ← Set.ncard_union_eq]
  · congr 1; ext t; simp only [Set.mem_union, Set.mem_setOf_eq]; rw [← and_or_left]
    refine and_congr_right fun _ => by omega
  · rw [Set.disjoint_left]
    rintro t ⟨-, a⟩ ⟨-, b⟩; omega

/-- For all labels in `F^m` the two graphs are complementary threshold graphs, and the standard
sets are their cliques. The numbers of cliques of each size are differences of dimensions. -/
theorem two_graphs (ext : Extreme M m) {x : I → Fin m → F} {y : J → Fin m → F}
    (labels : Labels M x y) :
    colGraph y = (rowGraph x)ᶜ ∧ Threshold (rowGraph x) ∧
    (∀ S, Standard ColexLess x S ↔ (rowGraph x).IsClique (S : Set (Fin m))) ∧
    (∀ S, Standard (Function.swap ColexLess) y S ↔ (colGraph y).IsClique (S : Set (Fin m))) ∧
    (∀ k, cliqueNumber (rowGraph x) (k+1) + degreeDim x k = degreeDim x (k+1)) ∧
    ∀ k, cliqueNumber (colGraph y) (k+1) + degreeDim y k = degreeDim y (k+1) := by
  have f := coordinates ext labels
  obtain ⟨a, b, c, t⟩ := f.tight
  rw [row_same, col_same]
  refine ⟨c, t, fun S => ?_, fun S => ?_, degrees f.sep a, degrees f.transpose.sep b⟩
  · rw [standard_iff]
    exact SignProjection.Front.Parity.two_cliques sums_colex f.sep a S
  · rw [standard_iff]
    exact SignProjection.Front.Parity.two_cliques sums_colex.swap f.transpose.sep b S

#print axioms two_graphs

omit [Fintype I] [Fintype J] in
/-- The numbers of cliques of each size determine a threshold graph. -/
theorem determined [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : Threshold G) (hH : Threshold H) (same : ∀ k, cliqueNumber G k = cliqueNumber H k) :
    Nonempty (G ≃g H) :=
  SignProjection.Front.Threshold.determined hG hH same

/-- The isomorphism types of the two graphs do not depend on the labels. -/
theorem same_types (ext : Extreme M m) {x x' : I → Fin m → F} {y y' : J → Fin m → F}
    (labels : Labels M x y) (labels' : Labels M x' y') :
    Nonempty (rowGraph x ≃g rowGraph x') ∧ Nonempty (colGraph y ≃g colGraph y') := by
  have f := coordinates ext labels
  have f' := coordinates ext labels'
  rw [row_same, row_same, col_same, col_same]
  exact ⟨SignProjection.Front.Parity.same_type f.sep f'.sep f.tight.1 f'.tight.1
      f.tight.2.2.2 f'.tight.2.2.2 (f.span.trans f'.span.symm),
    SignProjection.Front.Parity.same_type f.transpose.sep f'.transpose.sep f.tight.2.1
      f'.tight.2.1 f.threshold_right f'.threshold_right
      (f.transpose.span.trans f'.transpose.span.symm)⟩

/-- The columns `c 1, …, c m` are a basis of the column space modulo two. Each row is labelled
by its entries in these columns, and each column by its coordinates in the basis. -/
def ColumnLabels (M : Matrix I J ℝ) (c : Fin m → J) (y : J → Fin m → F) : Prop :=
  LinearIndependent F (fun k => (parity M).col (c k)) ∧
    Labels M (fun i k => parity M i (c k)) y

private theorem frame (ext : Extreme M m) {c : Fin m → J} {y : J → Fin m → F}
    (h : ColumnLabels M c y) : ∃ f : Frame M m, (f.p = fun k => (parity M).col (c k)) ∧
      f.q = fun k j => y j k :=
  ⟨⟨extreme ext, fun k => (parity M).col (c k), fun k j => y j k, h.1, fun k => ⟨c k, rfl⟩,
    fun i j => h.2 i j⟩, rfl, rfl⟩

/-- Every basis of columns gives labels. -/
theorem column_labels (ext : Extreme M m) :
    (∃ c : Fin m → J, LinearIndependent F (fun k => (parity M).col (c k))) ∧
    ∀ c : Fin m → J, LinearIndependent F (fun k => (parity M).col (c k)) →
      ∃! y, ColumnLabels M c y := by
  constructor
  · obtain ⟨f⟩ := (extreme ext).frame
    choose c hc using f.choice
    exact ⟨c, by have := f.indep; rwa [show f.p = _ from funext hc] at this⟩
  · intro c ind
    have top : Submodule.span F (Set.range fun k => (parity M).col (c k)) =
        Submodule.span F (Set.range (parity M).col) := by
      refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
      · rintro _ ⟨k, rfl⟩; exact ⟨c k, rfl⟩
      · rw [finrank_span_eq_card ind, Fintype.card_fin, Matrix.finrank_span_range_col]
        exact (extreme ext).parity.le
    have expand (j : J) : ∃ v : Fin m → F, ∑ k, v k • (parity M).col (c k) = (parity M).col j := by
      rw [← Submodule.mem_span_range_iff_exists_fun F, top]
      exact Submodule.subset_span ⟨j, rfl⟩
    choose y hy using expand
    refine ⟨y, ⟨ind, fun i j => ?_⟩, fun y' h' => ?_⟩
    · have h := congrFun (hy j) i
      rw [Finset.sum_apply] at h
      exact h.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    · funext j k
      have eq : ∑ i, y' j i • (parity M).col (c i) = ∑ i, y j i • (parity M).col (c i) := by
        rw [hy]
        funext i
        rw [Finset.sum_apply]
        exact ((h'.2 i j).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)).symm
      exact Fintype.linearIndependent_iffₛ.1 ind (y' j) (y j) eq k

/-- For the table or for its transpose, the graph of the columns has an isolated vertex for
every choice of a basis of columns. -/
theorem isolated_vertex (pos : 0 < m) (ext : Extreme M m) :
    (∀ (c : Fin m → J) (y : J → Fin m → F), ColumnLabels M c y →
      ∃ v, IsolatedVertex (colGraph y) v) ∨
    ∀ (c : Fin m → I) (x : I → Fin m → F), ColumnLabels M.transpose c x →
      ∃ v, IsolatedVertex (colGraph x) v := by
  have e := extreme ext
  have e' : Extreme M.transpose m := ⟨fun j i => ext.bits i j, ext.cols, ext.rows,
    e.transpose.rank, by rw [front_same]; exact e.transpose.pair⟩
  by_contra! h
  obtain ⟨⟨c, y, hy, no⟩, ⟨c', x, hx, no'⟩⟩ := h
  obtain ⟨f, -, hf⟩ := frame ext hy
  obtain ⟨g, -, hg⟩ := frame e' hx
  rcases f.orient g pos with ⟨v, hv⟩ | ⟨v, hv⟩
  · refine no v ?_
    rw [col_same, ← hf]; exact hv
  · refine no' v ?_
    rw [col_same, ← hg]; exact hv

/-- For an isolated vertex `v` keep the rows with a zero in the basis column `c v`. They are
half of the rows. The only two columns that agree on these rows are the zero column and
`c v`. -/
theorem two_halves (ext : Extreme M m) {c : Fin m → J} {y : J → Fin m → F}
    (labels : ColumnLabels M c y) {v : Fin m} (iso : IsolatedVertex (colGraph y) v) :
    2 * {i | M i (c v) = 0}.ncard = Fintype.card I ∧
    ∃ z, M.col z = 0 ∧ z ≠ c v ∧ ∀ j j', j ≠ j' →
      ((∀ i, M i (c v) = 0 → M i j = M i j') ↔ (j = z ∧ j' = c v) ∨ (j = c v ∧ j' = z)) := by
  classical
  obtain ⟨f, hp, hq⟩ := frame ext labels
  have iso' : ∀ j, ¬ f.H.Adj v j := by
    intro j h
    refine iso j ?_
    rw [col_same, ← hq]; exact h
  have half (i : I) : f.p v i = 0 ↔ M i (c v) = 0 := by
    rw [hp]
    change (if M i (c v) = 0 then (0:F) else 1) = 0 ↔ _
    split_ifs with h <;> simp [h]
  have unit : ∀ j, f.q j (c v) = if j = v then 1 else 0 := by
    obtain ⟨w, hw, h⟩ := f.unit v
    have : c v = w := f.sep_q _ _ fun j => by
      have e : (parity M).col (c v) = (parity M).col w :=
        (congrFun hp v).symm.trans hw
      have h1 := f.combination (c v)
      have h2 := f.combination w
      have := Fintype.linearIndependent_iffₛ.1 f.indep (fun i => f.q i (c v))
        (fun i => f.q i w) (h1.trans (Eq.trans e h2.symm))
      exact this j
    rw [this]; exact h
  have card := f.half_card v iso'
  have count : {i | M i (c v) = 0}.ncard = Fintype.card (f.Half v) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => (half i).symm)
  refine ⟨by rw [count, card.1, card.2], ?_⟩
  obtain ⟨z, hz⟩ := (extreme ext).zeroes.2
  have ne : z ≠ c v := by
    intro h
    refine f.indep.ne_zero v ?_
    rw [hp]
    funext i
    have : M i (c v) = 0 := by rw [← h]; exact congrFun hz i
    simp [parity, Matrix.col, this]
  have zero (i : I) : M i z = 0 := congrFun hz i
  refine ⟨z, hz, ne, fun j j' hj => ⟨fun agree => ?_, ?_⟩⟩
  · have cut {a b : J} (ha : a ≠ c v) (hb : b ≠ c v)
        (h : ∀ i, M i (c v) = 0 → M i a = M i b) : a = b :=
      f.delete_col v iso' unit ha hb fun i => h i.val ((half _).1 i.property)
    by_cases h1 : j = c v
    · refine Or.inr ⟨h1, cut (fun h => hj (h1.trans h.symm)) ne fun i hi => ?_⟩
      rw [zero, ← agree i hi, h1, hi]
    · by_cases h2 : j' = c v
      · refine Or.inl ⟨cut h1 ne fun i hi => ?_, h2⟩
        rw [zero, agree i hi, h2, hi]
      · exact absurd (cut h1 h2 agree) hj
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) i hi
    · rw [zero, hi]
    · rw [zero, hi]

#print axioms two_halves

end FiniteMath.Verification.ProductParityGraphs
