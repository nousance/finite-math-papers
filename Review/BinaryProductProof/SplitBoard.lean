module

public import Review.BinaryProductProof.SplitGraph

@[expose] public section

/-! # Rank and reduction of the stable set versus clique table

The empty set reads the constant sign. Each singleton reads membership
of its vertex. Since a stable set and a clique meet at most once, every
row and column is an affine combination of the corresponding empty and
singleton entries.
-/

noncomputable section
namespace SignProjection.Split

open Finset Module
open scoped Classical

variable {V : Type}

def emptyStable (G : Graph V) : Stable G := ⟨∅, by simp⟩
def emptyClique (G : Graph V) : Clique G := ⟨∅, by simp⟩

def singleStable (G : Graph V) (i : V) : Stable G :=
  ⟨{i}, by simp [G.irrefl]⟩

def singleClique (G : Graph V) (i : V) : Clique G :=
  ⟨{i}, by simp⟩

variable {G : Graph V}

lemma board_empty_stable (b : Clique G) : board G (emptyStable G) b = 1 := by
  simp [board,emptyStable]

lemma board_empty_clique (a : Stable G) : board G a (emptyClique G) = 1 := by
  simp [board,emptyClique]

lemma board_single_stable (i : V) (b : Clique G) :
    board G (singleStable G i) b = if i ∈ b.val then -1 else 1 := by
  simp [board,singleStable,disjoint_singleton_left]

lemma board_single_clique (a : Stable G) (i : V) :
    board G a (singleClique G i) = if i ∈ a.val then -1 else 1 := by
  simp [board,singleClique,disjoint_singleton_right]

lemma inter_le_one (a : Stable G) (b : Clique G) : #(a.val ∩ b.val) ≤ 1 := by
  apply card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  exact by_contra fun ne => a.property i ia j ja (b.property i ib j jb ne)

private lemma eval_sum (a b : Finset V) (h : #(a ∩ b) ≤ 1) :
    (if Disjoint a b then (1:ℝ) else -1) =
      1 + ∑ i ∈ b, ((if i ∈ a then -1 else 1) - 1) := by
  by_cases hd : Disjoint a b
  · rw [ite_eq_left hd, sum_eq_zero, add_zero]
    intro i hi
    simp [show i ∉ a from fun ha => disjoint_left.mp hd ha hi]
  obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp hd
  rw [ite_eq_right hd, sum_eq_single_of_mem i ib]
  · norm_num [ia]
  intro j jb ne
  have ja : j ∉ a := fun ja =>
    ne (card_le_one_iff.mp h (mem_inter.mpr ⟨ja,jb⟩) (mem_inter.mpr ⟨ia,ib⟩))
  simp [ja]

lemma board_col_eq (b : Clique G) :
    (board G).col b = (board G).col (emptyClique G) +
      ∑ i ∈ b.val, ((board G).col (singleClique G i) - (board G).col (emptyClique G)) := by
  funext a
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Matrix.col_apply,
    board_single_clique, board_empty_clique]
  exact eval_sum _ _ (inter_le_one a b)

lemma board_row_eq (a : Stable G) :
    (board G).row a = (board G).row (emptyStable G) +
      ∑ i ∈ a.val, ((board G).row (singleStable G i) - (board G).row (emptyStable G)) := by
  funext b
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Matrix.row_apply,
    board_single_stable, board_empty_stable]
  have h : #(b.val ∩ a.val) ≤ 1 := by rw [inter_comm]; exact inter_le_one a b
  simpa only [board,Matrix.of_apply,disjoint_comm (a := b.val)] using eval_sum _ _ h

private def generators (G : Graph V) : Option V → Stable G → ℝ
  | none => (board G).col (emptyClique G)
  | some i => (board G).col (singleClique G i) - (board G).col (emptyClique G)

private lemma span_generators (G : Graph V) :
    Submodule.span ℝ (Set.range (board G).col) =
      Submodule.span ℝ (Set.range (generators G)) := by
  let W := Submodule.span ℝ (Set.range (generators G))
  have gen (i) : generators G i ∈ W := Submodule.subset_span (Set.mem_range_self _)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    rw [board_col_eq b]
    exact W.add_mem (gen none) (Submodule.sum_mem _ fun i _ => gen (some i))
  · apply Submodule.span_le.mpr
    have col (b) : (board G).col b ∈ Submodule.span ℝ (Set.range (board G).col) :=
      Submodule.subset_span (Set.mem_range_self _)
    rintro _ ⟨(_|i),rfl⟩
    · exact col _
    · exact Submodule.sub_mem _ (col _) (col _)

variable [Fintype V]

private lemma independent (G : Graph V) : LinearIndependent ℝ (generators G) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have empty := congrFun hc (emptyStable G)
  simp [Fintype.sum_option, Finset.sum_apply, generators, board_empty_stable] at empty
  rintro (_|i)
  · exact empty
  have h := congrFun hc (singleStable G i)
  rw [Fintype.sum_option, Pi.add_apply, Finset.sum_apply,
    sum_eq_single_of_mem i (mem_univ _)] at h
  · norm_num [generators, board_empty_clique, board_single_clique, singleStable, empty] at h
    exact h
  · intro j _ ne
    simp [generators, board_empty_clique, board_single_clique, singleStable, ne]

/-- The constant column and the singleton differences form a basis. -/
theorem board_rank (G : Graph V) : (board G).rank = Fintype.card V + 1 := by
  rw [← Matrix.finrank_span_range_col, span_generators, finrank_span_eq_card (independent G),
    Fintype.card_option]

omit [Fintype V] in
/-- Empty sets rule out opposite rows and columns. Singletons distinguish
membership of every vertex on the other side. -/
theorem board_reduced (G : Graph V) : Reduced (board G).row ∧ Reduced (board G).col := by
  constructor
  · constructor
    · intro a b same
      apply Subtype.ext
      ext i
      have h := same (singleClique G i)
      rw [Matrix.row_apply, Matrix.row_apply, board_single_clique, board_single_clique] at h
      by_cases ha : i ∈ a.val <;> by_cases hb : i ∈ b.val <;> norm_num [ha,hb] at h <;> simp [ha,hb]
    · intro a b opp
      have h := opp (emptyClique G)
      norm_num [board_empty_clique] at h
  · constructor
    · intro a b same
      apply Subtype.ext
      ext i
      have h := same (singleStable G i)
      rw [Matrix.col_apply, Matrix.col_apply, board_single_stable, board_single_stable] at h
      by_cases ha : i ∈ a.val <;> by_cases hb : i ∈ b.val <;> norm_num [ha,hb] at h <;> simp [ha,hb]
    · intro a b opp
      have h := opp (emptyStable G)
      norm_num [board_empty_stable] at h

end SignProjection.Split
