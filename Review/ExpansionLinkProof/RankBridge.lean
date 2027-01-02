module

public import Review.ExpansionLinkProof.RankDefs
public import Review.ExpansionLinkProof.Support

@[expose] public section

/-! # The counts of this file in the finished library -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Finset Module
open scoped Classical Matrix
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.Links

variable {m n d k : ℕ}

theorem maximal_iff {V : Space m} : Maximal k V ↔ V ∈ Partition.family m k :=
  ExpansionLinkSupport.maximal_iff_family (V := V)

theorem witness_iff {A : Board m n} : Witness k A ↔ Fiber.hits (Partition.family m k) A := by
  simp only [Witness, maximal_iff]
  rfl

theorem count_eq (m n d : ℕ) (E : Board m n → Prop) : count m n d E = Fiber.count m n d E := rfl

theorem count_congr {E F : Board m n → Prop}
    (h : ∀ x : Fin m → Fin n → Bool, (board x).rank = d → (E (board x) ↔ F (board x))) :
    count m n d E = count m n d F := by
  unfold count
  congr 1
  refine filter_congr fun x _ => and_congr_right (h x)

theorem ranked_full (d n : ℕ) : ranked d n d = Fiber.fullCount d n := by
  simp only [ranked, count, Fiber.fullCount, and_true]
  rfl

theorem blocks_eq (m a : ℕ) : blocks m a = Fiber.blocks m a := by
  unfold blocks Fiber.blocks
  split
  · rfl
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), mul_zero]

theorem blocks_card (hd : d + k = m) : (Partition.family m k).card = blocks m d := by
  rw [blocks_eq, Fiber.blocks_eq hd]

theorem same_comm {A : Board m n} {i j : Fin m} : Same A i j ↔ Same A j i := by
  unfold Same
  rw [eq_comm, neg_eq_iff_eq_neg.symm, eq_comm (a := -A i)]

theorem same_trans {A : Board m n} {i j l : Fin m} (h : Same A i j) (h' : Same A j l) :
    Same A i l := by
  unfold Same at *
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] <;> simp

theorem types_eq (A : Board m n) : types A = Fiber.types A := by
  rw [← Boundary.Verification.RankFour.types_eq, types, Boundary.Verification.RankFour.types]
  have hf (i : Fin m) : Same A i (Boundary.Verification.RankFour.firstRow A i) := by
    unfold Boundary.Verification.RankFour.firstRow
    exact (mem_filter.mp (min'_mem _ _)).2
  have hm (i j : Fin m) (h : Same A i j) : Boundary.Verification.RankFour.firstRow A i ≤ j := by
    unfold Boundary.Verification.RankFour.firstRow
    apply min'_le
    rw [mem_filter]
    exact ⟨mem_univ _, h⟩
  congr 1
  ext i
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨i, mem_univ _, le_antisymm (hm i i (Or.inl rfl)) ?_⟩
    by_contra! hlt
    exact h _ hlt (hf i)
  · rintro ⟨j, -, rfl⟩
    refine ⟨mem_univ _, fun l hl hs => ?_⟩
    exact absurd (hm j l (same_trans (hf j) hs)) (not_le.mpr hl)

theorem sector_eq (m n d a b : ℕ) : sector m n d a b = Fiber.sector m n d a b := by
  simp only [sector, types_eq]
  rfl

/-- A witness at the deficiency of the rank means that there are only `d` types. -/
theorem witness_types {A : Board m n} (hd : d + k = m) (hr : A.rank = d) :
    Witness k A ↔ types A = d := by
  rw [witness_iff, types_eq, Fiber.hits_iff_types hd hr]

theorem low_total (m n s : ℕ) (hm : s ≤ m) (hn : s ≤ n) (h3 : s ≤ 3) :
    ranked m n s + blocks m s * blocks n s * ranked s s s =
      blocks m s * ranked s n s + blocks n s * ranked s m s := by
  have h := Fiber.low_count (Nat.add_sub_of_le hm) (Nat.add_sub_of_le hn) h3
  rw [blocks_card (Nat.add_sub_of_le hm), blocks_card (Nat.add_sub_of_le hn)] at h
  have hr : ranked m n s = Fiber.count m n s fun _ => True := rfl
  rw [hr, ranked_full, ranked_full, ranked_full]
  exact h

theorem rank_pos (hm : 0 < m) (hn : 0 < n) (x : Fin m → Fin n → Bool) : 0 < (board x).rank := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [← Matrix.finrank_span_range_col, Submodule.finrank_eq_zero] at h
  have hc : (board x).col ⟨0, hn⟩ ∈ Submodule.span ℝ (Set.range (board x).col) :=
    Submodule.subset_span ⟨_, rfl⟩
  rw [h, Submodule.mem_bot] at hc
  have he : board x ⟨0, hm⟩ ⟨0, hn⟩ = 0 := congrFun hc _
  change (if x ⟨0, hm⟩ ⟨0, hn⟩ then (1:ℝ) else -1) = 0 at he
  split at he <;> norm_num at he

/-- Split all arrays by their rank. -/
theorem rank_split (hm : 0 < m) (hn : 0 < n) :
    ∑ s ∈ Ico 1 (m+1), ranked m n s = 2^(m*n) := by
  have hc : (univ : Finset (Fin m → Fin n → Bool)).card = 2^(m*n) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, mul_comm]
  have hmap : ∀ x ∈ (univ : Finset (Fin m → Fin n → Bool)), (board x).rank ∈ Ico 1 (m+1) :=
    fun x _ => mem_Ico.mpr ⟨rank_pos hm hn x, Nat.lt_succ_of_le (Matrix.rank_le_height _)⟩
  rw [← hc, card_eq_sum_card_fiberwise hmap]
  exact sum_congr rfl fun s _ => by simp only [ranked, count, and_true]

theorem full_split (d n : ℕ) (h1 : 1 ≤ d) (hn : d ≤ n) :
    ranked d n d + ∑ s ∈ Ico 1 d, ranked d n s = 2^(d*n) := by
  rw [← rank_split (by omega) (by omega : 0 < n), sum_Ico_succ_top h1, add_comm]

theorem four_total (m n : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ranked m n 4 + blocks m 4 * blocks n 4 * ranked 4 4 4 =
      blocks m 4 * ranked 4 n 4 + blocks n 4 * ranked 4 m 4 + Fiber.fourth m n := by
  have h := Fiber.rank_four_count hm hn
  have hr : ranked m n 4 = Fiber.count m n 4 fun _ => True := rfl
  rw [hr, ranked_full, ranked_full, ranked_full]
  simp only [blocks_eq]
  exact h

end FiniteMath.Verification.ExpansionLinkRank
end
