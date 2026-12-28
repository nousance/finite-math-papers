module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.BinaryProductProof.MoreStable
public import Review.BinaryProductProof.MoreRectangle

@[expose] public section

/-! # Stable sets and cliques of a graph, and rectangles

The numbers of stable sets and of cliques of a graph with `d` vertices, the empty set
included in both. The second part compares the graphs at equality with the two choices of
origin in the comparison `ProductOrigin`, and gives the least number of all-one rectangles
for both choices. -/

noncomputable section
namespace FiniteMath.Verification.ProductGraphs

open Set Module

/-! ## Graphs -/

variable {V W : Type} {d k m : ℕ}

def stableSets (G : SimpleGraph V) : Set (Set V) := {S | G.IsIndepSet S}

def cliques (G : SimpleGraph V) : Set (Set V) := {C | G.IsClique C}

/-- The join of a stable set, the first `m` vertices, and a clique, the other vertices. -/
def join (d m : ℕ) : SimpleGraph (Fin d) where
  Adj i j := i ≠ j ∧ (m ≤ i.val ∨ m ≤ j.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The size test for the two numbers, doubled. Level zero needs no test. -/
def Eligible (d k a b : ℕ) : Prop :=
  k ≤ d ∧ (k = 0 ∨ ((d-k+2)*2^k < 2*a ∧ (d-k+2)*2^k < 2*b))

def value (d k : ℕ) := (2^(d-k)+k)*2^k*(d-k+1)

/-- The numbers for the join. The complement exchanges them. -/
theorem numbers (le : m ≤ d) :
    (stableSets (join d m)).ncard = 2^m+(d-m) ∧ (cliques (join d m)).ncard = (m+1)*2^(d-m) ∧
    stableSets (join d m)ᶜ = cliques (join d m) ∧ cliques (join d m)ᶜ = stableSets (join d m) := by
  have c := SignProjection.Graphs.join_counts le
  exact ⟨c.1, c.2, SignProjection.Graphs.stable_compl _, SignProjection.Graphs.cliq_compl _⟩

#print axioms numbers

/-- The bound at every level. -/
theorem bound [Fintype V] (G : SimpleGraph V)
    (test : Eligible (Fintype.card V) k (stableSets G).ncard (cliques G).ncard) :
    (stableSets G).ncard * (cliques G).ncard ≤ value (Fintype.card V) k := by
  exact SignProjection.Graphs.graph_bound G rfl test

#print axioms bound

/-- Equality holds for the join of a clique with `k` vertices and a stable set, for its
complement, and in one case for the parameters of level two. At `k = 0` the graph has no
edge or all edges. -/
theorem equality [Fintype V] (G : SimpleGraph V) (dim : Fintype.card V = d)
    (test : Eligible d k (stableSets G).ncard (cliques G).ncard) :
    (stableSets G).ncard * (cliques G).ncard = value d k ↔
      Nonempty (G ≃g join d (d-k)) ∨ Nonempty (Gᶜ ≃g join d (d-k)) ∨
      (d = 4 ∧ k = 1 ∧ (Nonempty (G ≃g join d 2) ∨ Nonempty (Gᶜ ≃g join d 2))) := by
  exact SignProjection.Graphs.graph_equality G dim test

#print axioms equality

/-- At a positive level such graphs exist exactly under this condition. -/
theorem attained (pos : 1 ≤ k) (le : k ≤ d) :
    (∃ G : SimpleGraph (Fin d), Eligible d k (stableSets G).ncard (cliques G).ncard ∧
      (stableSets G).ncard * (cliques G).ncard = value d k) ↔ (d-k+2)*2^k ≤ 2^(d-k+1) := by
  exact SignProjection.Graphs.graph_attained pos le

#print axioms attained

/-- The first two steps. Only the graphs with no edge or with all edges reach the first
value. For every other graph the product is at most the second. -/
theorem first_steps [Fintype V] (G : SimpleGraph V) (dim : Fintype.card V = d) :
    (stableSets G).ncard * (cliques G).ncard ≤ (d+1)*2^d ∧
    ((stableSets G).ncard * (cliques G).ncard = (d+1)*2^d ↔ G = ⊤ ∨ G = ⊥) ∧
    (G ≠ ⊤ → G ≠ ⊥ → (stableSets G).ncard * (cliques G).ncard ≤ d*(2^d+2)) := by
  exact SignProjection.Graphs.first_steps G dim

#print axioms first_steps

/-- The table of intersections determines the graph. With the two sides exchanged it
determines the complement. -/
theorem determines (G : SimpleGraph V) (H : SimpleGraph W) :
    ((∃ (e : stableSets G ≃ stableSets H) (f : cliques G ≃ cliques H),
        ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val) ↔ Nonempty (G ≃g H)) ∧
    ((∃ (e : stableSets G ≃ cliques H) (f : cliques G ≃ stableSets H),
        ∀ S C, Disjoint S.val C.val ↔ Disjoint (e S).val (f C).val) ↔ Nonempty (Gᶜ ≃g H)) := by
  exact ⟨SignProjection.Graphs.determines, SignProjection.Graphs.determines_compl⟩

#print axioms determines

/-! ## The two choices of origin -/

abbrev Space (d : ℕ) := Fin d → ℝ

/-- The zero-one vectors of a family of vertex sets. -/
def incidence (F : Set (Set (Fin d))) : Set (Space d) := (fun S => S.indicator fun _ => 1) '' F

/-- An invertible map on one side and its inverse transpose on the other. The two sides
may be exchanged. -/
def Equivalent (A B A' B' : Set (Space d)) : Prop :=
  ∃ T S : Space d ≃ₗ[ℝ] Space d, (∀ x y, T x ⬝ᵥ S y = x ⬝ᵥ y) ∧
    ((T '' A = A' ∧ S '' B = B') ∨ (T '' A = B' ∧ S '' B = A'))

/-- A word is the origin: the zero-one words in the first `m` coordinates, and the unit
vectors of the other coordinates. -/
def wordPoints {d : ℕ} (m : ℕ) : Set (Space d) :=
  {x | (∀ i, i.val < m → x i = 0 ∨ x i = 1) ∧ ∀ i, m ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, m ≤ i.val ∧ x = Pi.single i 1}

/-- The zero-one words with at most one entry one in the first `m` coordinates. -/
def wordTests {d : ℕ} (m : ℕ) : Set (Space d) :=
  {y | (∀ i, y i = 0 ∨ y i = 1) ∧
    ∀ i j, i.val < m → j.val < m → y i = 1 → y j = 1 → i = j}

/-- An isolated unit is the origin: zero, the sign words in the first `s` coordinates that
begin with one, and the unit vectors of the other coordinates. -/
def unitPoints {d : ℕ} (s : ℕ) : Set (Space d) :=
  {0} ∪ {x | (∀ i, i.val = 0 → x i = 1) ∧ (∀ i, i.val < s → x i = 1 ∨ x i = -1) ∧
      ∀ i, s ≤ i.val → x i = 0} ∪
    {x | ∃ i : Fin d, s ≤ i.val ∧ x = Pi.single i 1}

/-- In the first `s` coordinates `(e₁ - α eᵢ)/2` with `α = ±1`, then any zero-one word. -/
def unitTests {d : ℕ} (s : ℕ) : Set (Space d) :=
  {y | (∃ (i : Fin d) (α : ℝ), i.val < s ∧ (α = 1 ∨ α = -1) ∧
      ∀ l, l.val < s → y l = ((if l.val = 0 then 1 else 0) - if l = i then α else 0) / 2) ∧
    ∀ l, s ≤ l.val → y l = 0 ∨ y l = 1}

/-- With a word as origin, the two sides are the stable sets and the cliques of the join. -/
theorem word_origin (d m : ℕ) :
    incidence (stableSets (join d m)) = wordPoints m ∧
    incidence (cliques (join d m)) = wordTests m := by
  exact ⟨SignProjection.Graphs.stable_join, SignProjection.Graphs.cliq_join⟩

#print axioms word_origin

/-- With an isolated unit as origin, no graph gives the pair. -/
theorem unit_origin {s : ℕ} (hs : 3 ≤ s) (le : s ≤ d) (G : SimpleGraph (Fin d)) :
    ¬ Equivalent (incidence (stableSets G)) (incidence (cliques G))
      (unitPoints s) (unitTests s) := by
  exact SignProjection.Graphs.not_unit hs le G

#print axioms unit_origin

/-! ## Rectangles -/

/-- The ones of the table `x ⬝ y`, for `x` in `A` and `y` in `B`, are covered by `q` all-one
rectangles, given by their two sides. Only the parts of the sides in `A` and `B` matter. -/
def Cover (A B : Set (Space d)) (q : ℕ) : Prop :=
  ∃ X Y : Fin q → Set (Space d), ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 1 ↔ ∃ t, x ∈ X t ∧ y ∈ Y t

/-- The rectangles are disjoint as well. -/
def Partition (A B : Set (Space d)) (q : ℕ) : Prop :=
  ∃ X Y : Fin q → Set (Space d), ∀ x ∈ A, ∀ y ∈ B, (x ⬝ᵥ y = 1 ↔ ∃ t, x ∈ X t ∧ y ∈ Y t) ∧
    ∀ t u, x ∈ X t → y ∈ Y t → x ∈ X u → y ∈ Y u → t = u

/-- The rank of the table `x ⬝ y`. -/
def tableRank (A B : Set (Space d)) : ℕ :=
  finrank ℝ (Submodule.span ℝ (range fun (x : A) (y : B) => x.val ⬝ᵥ y.val))

/-- The table without its zero row and column, with a word as origin. One rectangle for each
coordinate is best possible. -/
theorem word_rectangles (dim : d = m+k) :
    (wordPoints (d := d) m \ {0}).ncard = 2^m+k-1 ∧
    (wordTests (d := d) m \ {0}).ncard = (m+1)*2^k-1 ∧
    tableRank (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) = d ∧
    IsLeast {q | Cover (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) q} (m+k) ∧
    IsLeast {q | Partition (wordPoints (d := d) m \ {0}) (wordTests m \ {0}) q} (m+k) := by
  exact SignProjection.Rectangles.word_table dim

#print axioms word_rectangles

/-- The table without its zero row and column, with an isolated unit as origin. The sizes and
the rank are the same as with a word, the number of rectangles is larger by `m - 1`. -/
theorem unit_rectangles (pos : 1 ≤ k) (hm : 1 ≤ m) (dim : d = m+k) :
    (unitPoints (d := d) (m+1) \ {0}).ncard = 2^m+k-1 ∧
    (unitTests (d := d) (m+1) \ {0}).ncard = (m+1)*2^k-1 ∧
    tableRank (unitPoints (d := d) (m+1) \ {0}) (unitTests (m+1) \ {0}) = d ∧
    IsLeast {q | Cover (unitPoints (d := d) (m+1) \ {0}) (unitTests (m+1) \ {0}) q} (2*m+k-1) ∧
    IsLeast {q | Partition (unitPoints (d := d) (m+1) \ {0}) (unitTests (m+1) \ {0}) q}
      (2*m+k-1) := by
  exact SignProjection.Rectangles.unit_table pos hm dim

#print axioms unit_rectangles

end FiniteMath.Verification.ProductGraphs
