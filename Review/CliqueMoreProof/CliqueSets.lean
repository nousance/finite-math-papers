module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-!
# Counting cliques inside a finite set of vertices

Vertices are natural numbers. Everything follows from deleting one vertex and from gluing two
vertex sets without edges between their differences.
-/
noncomputable section
namespace CliqueMore
open Finset
open scoped Classical

variable (G : SimpleGraph ℕ)

/-- Number of cliques inside U, with the empty one. -/
def cl (U : Finset ℕ) : ℕ := #(U.powerset.filter fun S : Finset ℕ => G.IsClique (S : Set ℕ))

variable {G} {U A B C : Finset ℕ} {v : ℕ}

lemma cl_empty : cl G ∅ = 1 := by simp [cl, filter_singleton]

lemma cl_pos : 0 < cl G U := card_pos.mpr ⟨∅, by simp⟩

lemma cl_mono (h : A ⊆ B) : cl G A ≤ cl G B :=
  card_le_card (filter_subset_filter _ (powerset_mono.mpr h))

lemma cl_le (U : Finset ℕ) : cl G U ≤ 2^#U := by
  rw [← card_powerset]; exact card_filter_le _ _

lemma cl_congr {H : SimpleGraph ℕ} (h : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ H.Adj x y) :
    cl G U = cl H U := by
  unfold cl
  congr 1
  refine filter_congr fun S hS => ?_
  rw [mem_powerset] at hS
  constructor <;> intro hc x hx y hy hne
  · exact (h x (hS hx) y (hS hy)).mp (hc hx hy hne)
  · exact (h x (hS hx) y (hS hy)).mpr (hc hx hy hne)

lemma cl_complete (h : G.IsClique (U : Set ℕ)) : cl G U = 2^#U := by
  rw [cl, filter_true_of_mem, card_powerset]
  exact fun S hS => h.subset (coe_subset.mpr (mem_powerset.mp hS))

/-- Delete a vertex. -/
lemma cl_insert (hv : v ∉ U) : cl G (insert v U) = cl G U + cl G (U.filter (G.Adj v)) := by
  unfold cl
  rw [powerset_insert, filter_union, card_union_of_disjoint]
  · congr 1
    symm
    apply card_bij (fun S _ => insert v S)
    · intro S hS
      obtain ⟨hs, hc⟩ := mem_filter.mp hS
      rw [mem_powerset] at hs
      refine mem_filter.mpr ⟨mem_image.mpr ⟨S, mem_powerset.mpr (hs.trans (filter_subset _ _)), rfl⟩, ?_⟩
      rw [coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hc, fun b hb _ => (mem_filter.mp (hs hb)).2⟩
    · intro S hS T hT he
      have out {S : Finset ℕ} (hS : S ∈ (U.filter (G.Adj v)).powerset.filter fun S : Finset ℕ => G.IsClique (S : Set ℕ)) : v ∉ S :=
        fun h => hv (mem_filter.mp (mem_powerset.mp (mem_filter.mp hS).1 h)).1
      rw [← erase_insert (out hS), ← erase_insert (out hT), he]
    · intro T hT
      obtain ⟨hs, hc⟩ := mem_filter.mp hT
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hs
      rw [mem_powerset] at hS
      rw [coe_insert, SimpleGraph.isClique_insert] at hc
      refine ⟨S, mem_filter.mpr ⟨mem_powerset.mpr fun x hx => mem_filter.mpr ⟨hS hx, ?_⟩, hc.1⟩, rfl⟩
      exact hc.2 x hx (fun e => hv (e ▸ hS hx))
  · rw [disjoint_left]
    intro S h1 h2
    obtain ⟨T, _, rfl⟩ := mem_image.mp (mem_filter.mp h2).1
    exact hv (mem_powerset.mp (mem_filter.mp h1).1 (mem_insert_self _ _))

/-- Glue along the intersection. -/
lemma cl_union (h : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬G.Adj x y) :
    cl G (A ∪ B) + cl G (A ∩ B) = cl G A + cl G B := by
  unfold cl
  refine Eq.trans ?_ (card_union_add_card_inter _ _)
  congr 2
  · ext S
    simp only [mem_union, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hs, hc⟩
      by_cases ha : S ⊆ A
      · exact .inl ⟨ha, hc⟩
      refine .inr ⟨fun x hx => ?_, hc⟩
      obtain ⟨y, hy, hn⟩ := not_subset.mp ha
      by_contra hb
      have yb := (mem_union.mp (hs hy)).resolve_left hn
      have xa := (mem_union.mp (hs hx)).resolve_right hb
      exact h x xa hb y yb hn (hc hx hy (fun e => hn (e ▸ xa)))
    · rintro (⟨hs, hc⟩ | ⟨hs, hc⟩)
      · exact ⟨hs.trans subset_union_left, hc⟩
      · exact ⟨hs.trans subset_union_right, hc⟩
  · ext S
    simp only [mem_inter, mem_filter, mem_powerset, subset_inter_iff]
    tauto

/-- A vertex that sees a clique adds one clique for each subset. -/
lemma cl_attach (hv : v ∉ U) (hA : U.filter (G.Adj v) = A) (hc : G.IsClique (A : Set ℕ)) :
    cl G (insert v U) = cl G U + 2^#A := by
  rw [cl_insert hv, hA, cl_complete hc]

lemma card_cl {n : ℕ} (G : SimpleGraph ℕ) (H : SimpleGraph (Fin n))
    (h : ∀ i j : Fin n, H.Adj i j ↔ G.Adj i j) :
    #(univ.filter fun S : Finset (Fin n) => H.IsClique (S : Set (Fin n))) = cl G (range n) := by
  apply card_bij (fun S _ => S.map Fin.valEmbedding)
  · intro S hS
    refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact mem_range.mpr i.isLt
    · intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact (h i j).mp ((mem_filter.mp hS).2 hi hj (fun e => hne (by rw [e])))
  · exact fun _ _ _ _ e => map_injective _ e
  · intro T hT
    obtain ⟨hs, hc⟩ := mem_filter.mp hT
    rw [mem_powerset] at hs
    refine ⟨univ.filter fun i : Fin n => i.val ∈ T, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro i hi j hj hne
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
      exact (h i j).mpr (hc hi hj (fun e => hne (Fin.ext e)))
    · ext x
      simp only [mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · exact fun hx => ⟨⟨x, mem_range.mp (hs hx)⟩, hx, rfl⟩

/-! ## A block -/

section Block

/-- Core vertices adjacent to all vertices e + x with x a binary digit of T. -/
def sees (G : SimpleGraph ℕ) (e L : ℕ) (C : Finset ℕ) (T : ℕ) : Finset ℕ :=
  {d ∈ C | ∀ x < L, T.testBit x → G.Adj d (e+x)}

lemma sum_two (L : ℕ) (f : ℕ → ℕ) :
    ∑ T ∈ range (2^(L+1)), f T = ∑ T ∈ range (2^L), f T + ∑ T ∈ range (2^L), f (2^L+T) := by
  rw [pow_succ, mul_two, sum_range_add]

/-- Cliques of a complete set C joined to L pairwise adjacent vertices. -/
lemma cl_slots (e L : ℕ) (hC : G.IsClique (C : Set ℕ)) (out : ∀ d ∈ C, d < e)
    (all : ∀ x < L, ∀ y < L, x ≠ y → G.Adj (e+x) (e+y)) :
    cl G (C ∪ Ico e (e+L)) = ∑ T ∈ range (2^L), 2^#(sees G e L C T) := by
  induction L generalizing C with
  | zero => simp [cl_complete hC, sees]
  | succ L ih =>
    have hv : e+L ∉ C ∪ Ico e (e+L) := by
      simp only [mem_union, mem_Ico, not_or]
      exact ⟨fun h => absurd (out _ h) (by omega), by omega⟩
    have hins : C ∪ Ico e (e+(L+1)) = insert (e+L) (C ∪ Ico e (e+L)) := by
      ext x; simp only [mem_union, mem_Ico, mem_insert]; by_cases hx : x ∈ C <;> simp [hx]; omega
    have hf : (C ∪ Ico e (e+L)).filter (G.Adj (e+L)) = C.filter (G.Adj (e+L)) ∪ Ico e (e+L) := by
      ext x
      simp only [mem_filter, mem_union, mem_Ico]
      constructor
      · tauto
      · rintro (h | h)
        · exact ⟨.inl h.1, h.2⟩
        · refine ⟨.inr h, ?_⟩
          have := all L (by omega) (x-e) (by omega) (by omega)
          rwa [Nat.add_sub_of_le h.1] at this
    rw [hins, cl_insert hv, hf, sum_two,
      ih hC out (fun x hx y hy => all x (by omega) y (by omega)),
      ih (C := C.filter (G.Adj (e+L))) (hC.subset (coe_subset.mpr (filter_subset _ _))) (fun d hd => out d (mem_filter.mp hd).1)
        (fun x hx y hy => all x (by omega) y (by omega))]
    congr 1
    · refine sum_congr rfl fun T hT => ?_
      congr 2
      ext d
      simp only [sees, mem_filter]
      refine and_congr_right fun _ => ⟨fun h x hx ht => ?_, fun h x hx => h x (by omega)⟩
      rcases (show x < L ∨ x = L by omega) with hx | rfl
      · exact h x hx ht
      · rw [Nat.testBit_lt_two_pow (mem_range.mp hT)] at ht
        exact absurd ht (by simp)
    · refine sum_congr rfl fun T hT => ?_
      congr 2
      ext d
      have hT := mem_range.mp hT
      simp only [sees, mem_filter]
      constructor
      · rintro ⟨⟨hc, ha⟩, h⟩
        refine ⟨hc, fun x hx ht => ?_⟩
        rcases (show x < L ∨ x = L by omega) with hx | rfl
        · rw [Nat.testBit_two_pow_add_gt hx] at ht
          exact h x hx ht
        · exact ha.symm
      · rintro ⟨hc, h⟩
        refine ⟨⟨hc, (h L (by omega) ?_).symm⟩, fun x hx ht => h x (by omega) ?_⟩
        · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hT]; rfl
        · rwa [Nat.testBit_two_pow_add_gt hx]

/-- The same with t further vertices, pairwise not adjacent and adjacent to the L vertices. -/
lemma cl_block (e L t : ℕ) (hC : G.IsClique (C : Set ℕ)) (out : ∀ d ∈ C, d < e)
    (all : ∀ x < L, ∀ y < L, x ≠ y → G.Adj (e+x) (e+y))
    (join : ∀ x < L, ∀ i < t, G.Adj (e+L+i) (e+x))
    (free : ∀ i < t, ∀ j < t, ¬G.Adj (e+L+i) (e+L+j)) :
    cl G (C ∪ Ico e (e+L+t)) = ∑ i ∈ range (t+1), ∑ T ∈ range (2^L),
      2^#{d ∈ C | (i = t ∨ G.Adj d (e+L+i)) ∧ ∀ x < L, T.testBit x → G.Adj d (e+x)} := by
  have main : ∀ j ≤ t, cl G (C ∪ Ico e (e+L+j)) =
      (∑ i ∈ range j, ∑ T ∈ range (2^L),
        2^#{d ∈ C | G.Adj d (e+L+i) ∧ ∀ x < L, T.testBit x → G.Adj d (e+x)}) +
      ∑ T ∈ range (2^L), 2^#(sees G e L C T) := by
    intro j hj
    induction j with
    | zero => simpa using cl_slots e L hC out all
    | succ j ih =>
      have hv : e+L+j ∉ C ∪ Ico e (e+L+j) := by
        simp only [mem_union, mem_Ico, not_or]
        exact ⟨fun h => absurd (out _ h) (by omega), by omega⟩
      have hins : C ∪ Ico e (e+L+(j+1)) = insert (e+L+j) (C ∪ Ico e (e+L+j)) := by
        ext x; simp only [mem_union, mem_Ico, mem_insert]; by_cases hx : x ∈ C <;> simp [hx]; omega
      have hf : (C ∪ Ico e (e+L+j)).filter (G.Adj (e+L+j)) =
          C.filter (G.Adj (e+L+j)) ∪ Ico e (e+L) := by
        ext x
        simp only [mem_filter, mem_union, mem_Ico]
        constructor
        · rintro ⟨h | h, ha⟩
          · exact .inl ⟨h, ha⟩
          · refine .inr ⟨h.1, ?_⟩
            by_contra hn
            have := free j (by omega) (x-(e+L)) (by omega)
            rw [Nat.add_sub_of_le (by omega)] at this
            exact this ha
        · rintro (h | h)
          · exact ⟨.inl h.1, h.2⟩
          · refine ⟨.inr ⟨h.1, by omega⟩, ?_⟩
            have := join (x-e) (by omega) j (by omega)
            rwa [Nat.add_sub_of_le h.1] at this
      rw [hins, cl_insert hv, ih (by omega), hf, sum_range_succ,
        cl_slots (C := C.filter (G.Adj (e+L+j))) e L (hC.subset (coe_subset.mpr (filter_subset _ _)))
          (fun d hd => out d (mem_filter.mp hd).1) all, add_right_comm]
      congr 2
      refine sum_congr rfl fun T _ => ?_
      congr 2
      ext d
      simp only [sees, mem_filter, and_assoc, G.adj_comm d (e+L+j)]
  rw [main t le_rfl, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun i hi => sum_congr rfl fun T _ => ?_
    have := mem_range.mp hi
    congr 2
    ext d
    simp [show i ≠ t by omega]
  · refine sum_congr rfl fun T _ => ?_
    congr 2
    ext d
    simp [sees]

end Block
end CliqueMore
