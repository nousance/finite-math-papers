module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The rank-six triple matrix

A direct proof of the covering number of the (6,3)-hypersimplex in
Grande, Padrol and Sanyal, Proposition 3.3. Overlaps are allowed.
The charging argument follows the OpenGoat finding by mcke0311
cited in Section 9.1. Here all charges are integral. -/

noncomputable section
namespace SignProjection.TripleCover

open Finset

abbrev Row := ↥((univ : Finset (Fin 6)).powersetCard 3)
abbrev Col := Fin 6 × Bool

def table : Matrix Row Col ℝ :=
  Matrix.of fun r j => if decide (j.1 ∈ r.val) = j.2 then 1 else 0

/-- The positive tests form a matrix T with Gram matrix 6I + 4J. Each
column sums to ten, so Tᵀ/6 − J/15 is a left inverse. Their sum is
three times the constant column, so they also span their complements. -/
theorem rank : table.rank = 6 := by
  let T : Matrix Row (Fin 6) ℝ := Matrix.of fun r i => if i ∈ r.val then 1 else 0
  apply le_antisymm
  · let W : Matrix (Fin 6) Col ℝ := Matrix.of fun i j =>
      if j.2 then (if i = j.1 then 1 else 0) else 1/3 - (if i = j.1 then 1 else 0)
    have span : T * W = table := by
      ext r ⟨j, b⟩
      have total : ∑ i, T r i = 3 := by
        simp [T, (mem_powersetCard.mp r.property).2]
      cases b <;> simp [W, table, Matrix.mul_apply, mul_sub, sum_sub_distrib, ← sum_mul, total]
      all_goals by_cases h : j ∈ r.val <;> norm_num [T, h]
    rw [← span]
    simpa using (Matrix.rank_mul_le_left T W).trans T.rank_le_card_width
  · let B : Matrix (Fin 6) Row ℝ := Matrix.of fun i r => 1/6 * T r i - 1/15
    have count : ∀ i j : Fin 6,
        (univ.filter fun r : Row => i ∈ r.val ∧ j ∈ r.val).card = if i = j then 10 else 4 := by
      decide +kernel
    have left : B * T = 1 := by
      ext i j
      have pair : ∑ r, T r i * T r j = if i = j then 10 else 4 := by
        simp only [T, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and, sum_boole, count]
        split <;> norm_num
      have single : ∑ r, T r j = 10 := by
        have ten := count j j
        simp at ten
        simp [T, sum_boole, ten]
      simp only [Matrix.mul_apply, B, Matrix.of_apply, sub_mul, mul_assoc,
        sum_sub_distrib, ← mul_sum, pair, single, Matrix.one_apply]
      split <;> norm_num
    have sub : T = table.submatrix id (fun i => (i, true)) := by ext; simp [T, table]
    have lo := Matrix.rank_mul_le_right B T
    rw [left, Matrix.rank_one, Fintype.card_fin, sub] at lo
    exact lo.trans (Matrix.rank_submatrix_le _ _ _)

/-- Removing the fixed bits embeds the rows into one layer of the remaining cube. -/
private theorem height (R : Finset Row) (C : Finset Col) (hr : R.Nonempty)
    (one : ∀ r ∈ R, ∀ j ∈ C, table r j = 1) :
    C.card ≤ 6 ∧ R.card ≤ (6 - C.card).choose ((6 - C.card) / 2) := by
  obtain ⟨s, hs⟩ := hr
  let K := C.image Prod.fst
  have fixed (r) (hr : r ∈ R) (j) (hj : j ∈ C) : decide (j.1 ∈ r.val) = j.2 := by
    simpa [table] using one r hr j hj
  have size : K.card = C.card := by
    refine card_image_iff.mpr fun i hi j hj e => Prod.ext e ?_
    rw [← fixed s hs i hi, ← fixed s hs j hj, e]
  have agree (r) (hr : r ∈ R) : r.val ∩ K = s.val ∩ K := by
    ext i
    by_cases h : i ∈ K
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      have eq := (fixed r hr j hj).trans (fixed s hs j hj).symm
      simpa [h] using eq
    · simp [h]
  have inj : R.card ≤ ((univ \ K).powersetCard (3 - (s.val ∩ K).card)).card := by
    refine card_le_card_of_injOn (fun r : Row => r.val \ K) ?_ ?_
    · intro r hr
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), ?_⟩
      rw [card_sdiff, inter_comm, agree r hr, (mem_powersetCard.mp r.property).2]
    · intro x hx y hy e
      apply Subtype.ext
      exact (sdiff_union_inter _ K).symm.trans <|
        (congrArg₂ (· ∪ ·) e ((agree x hx).trans (agree y hy).symm)).trans (sdiff_union_inter _ K)
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, size] at inj
  exact ⟨by simpa [size] using card_le_univ K, inj.trans (Nat.choose_le_middle _ _)⟩

/-- A rectangle has 18 units to share. The floor term accounts for the
exceptional widths one and two, where twice the height can exceed the share. -/
private theorem charge (R : Finset Row) (C : Finset Col) (hc : C.Nonempty)
    (one : ∀ r ∈ R, ∀ j ∈ C, table r j = 1) :
    2 * R.card ≤ 18 / C.card + 3 * (18 / C.card / 9) := by
  rcases R.eq_empty_or_nonempty with rfl | hr
  · simp
  obtain ⟨hw, hh⟩ := height R C hr one
  have bound : ∀ w : Fin 7, 0 < w.val →
      2 * (6 - w.val).choose ((6 - w.val) / 2) ≤ 18 / w.val + 3 * (18 / w.val / 9) := by
    decide +kernel
  exact (Nat.mul_le_mul_left 2 hh).trans (bound ⟨_, Nat.lt_succ_of_le hw⟩ (card_pos.mpr hc))

/-- Each column has ten ones. Any total charge below seventeen can
pay for at most nine of them. -/
private theorem column {q : ℕ} (R : Fin q → Finset Row) (C : Fin q → Finset Col)
    (cover : ∀ r j, table r j = 1 ↔ ∃ k, r ∈ R k ∧ j ∈ C k) (j : Col) :
    17 ≤ ∑ k with j ∈ C k, 18 / (C k).card := by
  let S := univ.filter fun k => j ∈ C k
  let c := fun k => 18 / (C k).card
  have ten : ∀ i : Col, (univ.filter fun r : Row => decide (i.1 ∈ r.val) = i.2).card = 10 := by
    decide +kernel
  have total : 10 ≤ ∑ k ∈ S, (R k).card := by
    rw [← ten j]
    refine (card_le_card ?_).trans card_biUnion_le
    intro r hr
    obtain ⟨k, hk, hj⟩ := (cover r j).mp (by simp [table, (mem_filter.mp hr).2])
    exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hj⟩, hk⟩
  have paid : 2 * ∑ k ∈ S, (R k).card ≤ ∑ k ∈ S, (c k + 3 * (c k / 9)) := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => charge _ _ ⟨j, (mem_filter.mp hk).2⟩
      fun r hr i hi => (cover r i).mpr ⟨k, hr, hi⟩
  have extra : 9 * ∑ k ∈ S, c k / 9 ≤ ∑ k ∈ S, c k := by
    rw [mul_sum]
    exact sum_le_sum fun k _ => Nat.mul_div_le _ _
  rw [sum_add_distrib, ← mul_sum] at paid
  change 17 ≤ ∑ k ∈ S, c k
  omega

/-- Every rectangle spends at most 18 units, even when a side is empty. -/
theorem lower {q : ℕ} (rows : Fin q → Set Row) (cols : Fin q → Set Col)
    (cover : ∀ r j, table r j = 1 ↔ ∃ k, r ∈ rows k ∧ j ∈ cols k) : 12 ≤ q := by
  classical
  let R := fun k => (rows k).toFinset
  let C := fun k => (cols k).toFinset
  have h : ∀ r j, table r j = 1 ↔ ∃ k, r ∈ R k ∧ j ∈ C k := by simpa [R, C] using cover
  have total : 12 * 17 ≤ q * 18 := calc
    12 * 17 = ∑ _ : Col, 17 := by simp [Col]
    _ ≤ ∑ j : Col, ∑ k with j ∈ C k, 18 / (C k).card := sum_le_sum fun j _ => column R C h j
    _ = ∑ k, (C k).card * (18 / (C k).card) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _ : Fin q, 18 := sum_le_sum fun k _ => Nat.mul_div_le _ _
    _ = q * 18 := by simp
  omega

end SignProjection.TripleCover
