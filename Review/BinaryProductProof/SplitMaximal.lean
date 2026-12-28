module

public import Review.BinaryProductProof.SplitBoard

@[expose] public section

/-! # All signs in the row and column spans

Fix the sign at the empty set. A sign vector in the span is determined
by the singleton values. If two singletons have the opposite sign,
their pair cannot be present, since its value would have magnitude
three. The two applications give a stable set and a clique respectively.
-/

noncomputable section
namespace SignProjection.Split

open Finset
open scoped Classical

variable {V I J : Type}

private lemma expand_row (M : Matrix I J ℝ) (base : J) (single : V → J) (vertices : J → Finset V)
    (expand : ∀ j, M.col j = M.col base +
      ∑ v ∈ vertices j, (M.col (single v) - M.col base))
    {x : J → ℝ} (span : x ∈ Submodule.span ℝ (Set.range M.row)) (j : J) :
    x j = x base + ∑ v ∈ vertices j, (x (single v) - x base) := by
  induction span using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Matrix.col_apply,
      Matrix.row_apply] using congrFun (expand j) i
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [Pi.add_apply, hy, hz, add_sub_add_comm, sum_add_distrib]
    ring
  | smul c y _ hy =>
    simp only [Pi.smul_apply, smul_eq_mul, hy, mul_add, mul_sub, mul_sum]

variable [Fintype V]

private lemma recognize (M : Matrix I J ℝ) (base : J) (single : V → J) (vertices : J → Finset V)
    (expand : ∀ j, M.col j = M.col base +
      ∑ v ∈ vertices j, (M.col (single v) - M.col base))
    (realize : ∀ R : Finset V,
      (∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬ ∃ j, vertices j = {a,b}) →
      ∃ i, M i base = 1 ∧ ∀ v, M i (single v) = if v ∈ R then -1 else 1)
    (x : J → ℝ) (sx : ∀ j, IsSign (x j))
    (span : x ∈ Submodule.span ℝ (Set.range M.row)) :
    ∃ i : I, ∃ s : ℝ, IsSign s ∧ ∀ j, x j = s * M i j := by
  let R := univ.filter fun v => x (single v) ≠ x base
  have neg (a : V) (ha : a ∈ R) : x (single a) = -x base :=
    sign_neg_of_ne (sx _) (sx _) (mem_filter.mp ha).2
  have formula := expand_row M base single vertices expand span
  have forbidden : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬ ∃ j, vertices j = {a,b} := by
    rintro a ha b hb ne ⟨j, hj⟩
    have bad := formula j
    rw [hj, sum_pair ne, neg a ha, neg b hb] at bad
    rcases sx base with h | h <;> rcases sx j with g | g <;> linarith
  obtain ⟨i, hi, read⟩ := realize R forbidden
  have values (v : V) : x (single v) = x base * M i (single v) := by
    rw [read]
    by_cases hv : v ∈ R
    · simp [hv, neg v hv]
    · have eq : x (single v) = x base := by simpa [R] using hv
      simp [hv, eq]
  refine ⟨i, x base, sx base, fun j => ?_⟩
  have mem : M.row i ∈ Submodule.span ℝ (Set.range M.row) :=
    Submodule.subset_span (Set.mem_range_self i)
  change x j = x base * M.row i j
  rw [formula j, expand_row M base single vertices expand mem j]
  simp only [Matrix.row_apply, hi, values, mul_add, mul_sum, mul_sub, mul_one]

theorem board_rows (G : Graph V) (x : Clique G → ℝ) (sx : ∀ j, IsSign (x j))
    (span : x ∈ Submodule.span ℝ (Set.range (board G).row)) :
    ∃ i : Stable G, ∃ s : ℝ, IsSign s ∧ ∀ j, x j = s * board G i j := by
  refine recognize (board G) (emptyClique G) (singleClique G) Subtype.val board_col_eq ?_
    x sx span
  intro R forbidden
  have stable : ∀ a ∈ R, ∀ b ∈ R, ¬ G.adj a b := by
    intro a ha b hb edge
    have ne : a ≠ b := by rintro rfl; exact G.irrefl _ edge
    exact forbidden a ha b hb ne ⟨⟨{a,b}, by simp [edge, G.symm _ _ edge]⟩, rfl⟩
  exact ⟨⟨R, stable⟩, board_empty_clique _, board_single_clique _⟩

theorem board_cols (G : Graph V) (x : Stable G → ℝ) (sx : ∀ i, IsSign (x i))
    (span : x ∈ Submodule.span ℝ (Set.range (board G).col)) :
    ∃ j : Clique G, ∃ s : ℝ, IsSign s ∧ ∀ i, x i = s * board G i j := by
  refine recognize (board G).transpose (emptyStable G) (singleStable G) Subtype.val
    board_row_eq ?_ x sx span
  intro R forbidden
  have clique : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → G.adj a b := by
    intro a ha b hb ne
    by_contra missing
    have opposite : ¬ G.adj b a := fun h => missing (G.symm _ _ h)
    exact forbidden a ha b hb ne ⟨⟨{a,b}, by simp [G.irrefl, missing, opposite]⟩, rfl⟩
  let b : Clique G := ⟨R, clique⟩
  exact ⟨b, board_empty_stable b, fun v => board_single_stable v b⟩

end SignProjection.Split
end
