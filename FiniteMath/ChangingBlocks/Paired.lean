module

public import FiniteMath.ChangingBlocks.Bound
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Paired sets of points are large

Let Z be a finite set of points with equal sums, such that every point has, for every
block, another point of Z that agrees with it outside the block. Some slot takes many
values on Z. The points with one of these values form a paired set for the other slots.
So the number of points is at least a product of numbers of values, which is the bound.

In the induction the points stay functions on all slots, and T is the set of the slots
that are still in use. Only blocks inside T count.
-/

open Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- If a slot takes at least N values on Z, and P has at least M/k points for each of
them, then P has at least N·M/k points. -/
theorem slices (Z P : Finset (ι → ℝ)) (i : ι) {N M k : ℕ}
    (many : N ≤ (Z.image fun z => z i).card)
    (each : ∀ c ∈ Z.image fun z => z i, M ≤ k * (P.filter fun z => z i = c).card) :
    N * M ≤ k * P.card := by
  calc N * M ≤ (Z.image fun z => z i).card * M := Nat.mul_le_mul_right _ many
    _ = ∑ _c ∈ Z.image fun z => z i, M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ Z.image fun z => z i, k * (P.filter fun z => z i = c).card :=
      Finset.sum_le_sum each
    _ ≤ k * P.card := by
      rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)

/-- Two different points with equal sums that agree outside B: the second is larger
somewhere in B. -/
theorem larger {B : Finset ι} {y z : ι → ℝ} (sums : ∑ i, y i = ∑ i, z i) (ne : y ≠ z)
    (out : ∀ i ∉ B, y i = z i) : ∃ i ∈ B, z i < y i := by
  by_contra no
  push Not at no
  have le : ∀ i ∈ univ, y i ≤ z i := fun i _ =>
    if h : i ∈ B then no i h else (out i h).le
  exact ne (funext fun i => (Finset.sum_eq_sum_iff_of_le le).mp sums i (mem_univ i))

/-- The rank of x among the values of slot i: the number of smaller values. -/
noncomputable def rank (Z : Finset (ι → ℝ)) (i : ι) (x : ℝ) : ℕ :=
  ((Z.image fun z => z i).filter fun c => c < x).card

omit [Fintype ι] in
theorem rank_lt {Z : Finset (ι → ℝ)} {z : ι → ℝ} (hz : z ∈ Z) (i : ι) :
    rank Z i (z i) < (Z.image fun z => z i).card := by
  refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z i, mem_image_of_mem _ hz, ?_⟩)
  exact lt_irrefl _

omit [Fintype ι] in
theorem rank_strict {Z : Finset (ι → ℝ)} {z : ι → ℝ} (hz : z ∈ Z) {i : ι} {x : ℝ}
    (h : z i < x) : rank Z i (z i) < rank Z i x := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨z i, ?_, ?_⟩)
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans h⟩
  · exact Finset.mem_filter.mpr ⟨mem_image_of_mem _ hz, h⟩
  · simp

/-- **Some slot takes many values.** If v(b-1) is less than the number of slots in T, then
some slot of T takes more than v values on a nonempty paired set. -/
theorem many_values {b v : ℕ} (hb : 2 ≤ b) {T : Finset ι} (hT : v * (b-1) < T.card)
    {Z : Finset (ι → ℝ)} {s : ℝ} (sums : ∀ z ∈ Z, ∑ i, z i = s) (nonempty : Z.Nonempty)
    (pairs : ∀ z ∈ Z, ∀ B ⊆ T, B.card = b → ∃ y ∈ Z, y ≠ z ∧ ∀ i ∉ B, y i = z i) :
    ∃ i ∈ T, v < (Z.image fun z => z i).card := by
  by_contra no
  push Not at no
  -- a point for which the sum of the powers (b+1)^rank is largest
  obtain ⟨z, hz, max⟩ := Finset.exists_max_image Z
    (fun z => ∑ i ∈ T, (b+1)^(rank Z i (z i))) nonempty
  -- b slots of T whose entries have the same rank k
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := T) (t := range v) (f := fun i => rank Z i (z i)) (n := b-1)
    (fun i hi => Finset.mem_range.mpr ((rank_lt hz i).trans_le (no i hi)))
    (by rwa [Finset.card_range])
  obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq (show b ≤ _ from Nat.le_of_pred_lt hk)
  have inT : B ⊆ T := hB.trans (Finset.filter_subset _ _)
  have same : ∀ i ∈ B, rank Z i (z i) = k := fun i hi => (Finset.mem_filter.mp (hB hi)).2
  obtain ⟨y, hy, ne, out⟩ := pairs z hz B inT cB
  obtain ⟨j, hj, lt⟩ := larger ((sums y hy).trans (sums z hz).symm) ne out
  have up : k+1 ≤ rank Z j (y j) := same j hj ▸ rank_strict hz lt
  refine absurd (max y hy) (not_le.mpr ?_)
  rw [← Finset.sum_sdiff inT, ← Finset.sum_sdiff inT]
  refine Nat.add_lt_add_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) ?_
  · rw [out i (Finset.mem_sdiff.mp hi).2]
  · calc ∑ i ∈ B, (b+1)^(rank Z i (z i)) = b * (b+1)^k := by
          rw [Finset.sum_congr rfl fun i hi => by rw [same i hi], Finset.sum_const, cB,
            smul_eq_mul]
      _ < (b+1)^(k+1) := by
          rw [pow_succ, Nat.mul_comm]
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) (by positivity)
      _ ≤ (b+1)^(rank Z j (y j)) := Nat.pow_le_pow_right (by omega) up
      _ ≤ ∑ i ∈ B, (b+1)^(rank Z i (y i)) :=
          Finset.single_le_sum (f := fun i => (b+1)^(rank Z i (y i)))
            (fun _ _ => Nat.zero_le _) hj

/-- What the induction carries: for the blocks in O inside T, every point of Z has a
partner in Z and a point of P. It is not needed that P is a subset of Z. -/
structure Good (O : Set (Finset ι)) (T : Finset ι) (Z P : Finset (ι → ℝ)) : Prop where
  pairs : ∀ z ∈ Z, ∀ B ⊆ T, B ∈ O → ∃ y ∈ Z, y ≠ z ∧ ∀ i ∉ B, y i = z i
  meets : ∀ z ∈ Z, ∀ B ⊆ T, B ∈ O → ∃ p ∈ P, ∀ i ∉ B, p i = z i

omit [Fintype ι] in
/-- The points with a given entry in slot i are good for the other slots. -/
theorem Good.slice {O : Set (Finset ι)} {T : Finset ι} {Z P : Finset (ι → ℝ)}
    (h : Good O T Z P) (i : ι) (c : ℝ) :
    Good O (T.erase i) (Z.filter fun z => z i = c) (P.filter fun z => z i = c) where
  pairs z hz B hB hO := by
    obtain ⟨hz, e⟩ := Finset.mem_filter.mp hz
    obtain ⟨y, hy, ne, out⟩ := h.pairs z hz B (hB.trans (Finset.erase_subset _ _)) hO
    exact ⟨y, Finset.mem_filter.mpr
      ⟨hy, (out i fun hi => Finset.notMem_erase i T (hB hi)).trans e⟩, ne, out⟩
  meets z hz B hB hO := by
    obtain ⟨hz, e⟩ := Finset.mem_filter.mp hz
    obtain ⟨y, hy, out⟩ := h.meets z hz B (hB.trans (Finset.erase_subset _ _)) hO
    exact ⟨y, Finset.mem_filter.mpr
      ⟨hy, (out i fun hi => Finset.notMem_erase i T (hB hi)).trans e⟩, out⟩

omit [Fintype ι] in
/-- If T itself is a block, there are two points in Z and one in P. -/
theorem Good.start {O : Set (Finset ι)} {T : Finset ι} {Z P : Finset (ι → ℝ)}
    (h : Good O T Z P) (hT : T ∈ O) (nonempty : Z.Nonempty) :
    2 ≤ Z.card ∧ 2 ≤ 2 * P.card := by
  obtain ⟨z, hz⟩ := nonempty
  obtain ⟨y, hy, ne, _⟩ := h.pairs z hz T subset_rfl hT
  obtain ⟨p, hp, _⟩ := h.meets z hz T subset_rfl hT
  have := Finset.one_lt_card.mpr ⟨y, hy, z, hz, ne⟩
  have := Finset.card_pos.mpr ⟨p, hp⟩
  omega

omit [Fintype ι] in
/-- One step of the induction: slot i takes at least N values on Z, and the points with
one of these values are at least M. -/
theorem count_step {Z P : Finset (ι → ℝ)} {i : ι} {N M : ℕ}
    (many : N ≤ (Z.image fun z => z i).card)
    (each : ∀ c, (Z.filter fun z => z i = c).Nonempty →
      M ≤ (Z.filter fun z => z i = c).card ∧ M ≤ 2 * (P.filter fun z => z i = c).card) :
    N * M ≤ Z.card ∧ N * M ≤ 2 * P.card := by
  have ne : ∀ c ∈ Z.image fun z => z i, (Z.filter fun z => z i = c).Nonempty := by
    intro c hc
    obtain ⟨z, hz, e⟩ := Finset.mem_image.mp hc
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, e⟩⟩
  refine ⟨?_, slices Z P i many fun c hc => (each c (ne c hc)).2⟩
  rw [← Nat.one_mul Z.card]
  exact slices Z Z i many fun c hc => by rw [Nat.one_mul]; exact (each c (ne c hc)).1

/-- The count for all blocks of b slots inside T. -/
theorem good_card {b : ℕ} (hb : 2 ≤ b) {m : ℕ} (hm : b ≤ m) :
    ∀ (T : Finset ι), T.card = m → ∀ (Z P : Finset (ι → ℝ)) (s : ℝ),
      (∀ z ∈ Z, ∑ i, z i = s) → Z.Nonempty → Good (allBlocks ι b) T Z P →
      bound m b ≤ Z.card ∧ bound m b ≤ 2 * P.card := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro T hT Z P s _ nonempty good
    rw [bound_self hb]
    exact good.start hT nonempty
  | succ m _ ih =>
    intro T hT Z P s sums nonempty good
    obtain ⟨i, hi, many⟩ := many_values (v := m/(b-1)) hb
      (by have := Nat.div_mul_le_self m (b-1); omega) sums nonempty good.pairs
    rw [bound_succ m hb, Nat.mul_comm]
    refine count_step many fun c ne => ?_
    exact ih (T.erase i) (by rw [Finset.card_erase_of_mem hi]; omega) _ _ s
      (fun z hz => sums z (Finset.mem_filter.mp hz).1) ne (good.slice i c)

/-- The count for the blocks of b slots inside T that contain the slot i. -/
theorem good_card_through (i : ι) {b : ℕ} (hb : 2 ≤ b) {m : ℕ} (hm : b ≤ m) :
    ∀ (T : Finset ι), i ∈ T → T.card = m → ∀ (Z P : Finset (ι → ℝ)) (s : ℝ),
      (∀ z ∈ Z, ∑ i, z i = s) → Z.Nonempty → Good (blocksThrough i b) T Z P →
      2^(m-b+1) ≤ Z.card ∧ 2^(m-b+1) ≤ 2 * P.card := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro T hi hT Z P s _ nonempty good
    rw [Nat.sub_self, Nat.zero_add, pow_one]
    exact good.start ⟨hT, hi⟩ nonempty
  | succ m hm ih =>
    intro T hi hT Z P s sums nonempty good
    -- two points with a common block differ in a slot other than i
    obtain ⟨z, hz⟩ := nonempty
    obtain ⟨B, iB, hB, cB⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.mpr hi) (n := b) (by rw [Finset.card_singleton]; omega)
      (by omega)
    obtain ⟨y, hy, ne, out⟩ := good.pairs z hz B hB ⟨cB, Finset.singleton_subset_iff.mp iB⟩
    have eq := (sums y hy).trans (sums z hz).symm
    obtain ⟨j, hj, lt⟩ := larger eq ne out
    obtain ⟨k, hk, gt⟩ := larger eq.symm ne.symm fun l hl => (out l hl).symm
    obtain ⟨l, hl, li, nl⟩ : ∃ l ∈ T, l ≠ i ∧ y l ≠ z l := by
      by_cases h : j = i
      · exact ⟨k, hB hk, fun e => by subst h; subst e; exact lt_asymm lt gt, gt.ne⟩
      · exact ⟨j, hB hj, h, lt.ne'⟩
    have many : 2 ≤ (Z.image fun z => z l).card := Finset.one_lt_card.mpr
      ⟨y l, mem_image_of_mem _ hy, z l, mem_image_of_mem _ hz, nl⟩
    rw [show m+1-b+1 = (m-b+1)+1 by omega, pow_succ, Nat.mul_comm]
    refine count_step many fun c ne => ?_
    exact ih (T.erase l) (Finset.mem_erase.mpr ⟨li.symm, hi⟩)
      (by rw [Finset.card_erase_of_mem hl]; omega) _ _ s
      (fun z hz => sums z (Finset.mem_filter.mp hz).1) ne (good.slice l c)

/-- A paired set and a set that meets all classes are good for the set of all slots. -/
theorem good_univ {O : Set (Finset ι)} {Z P : Finset (ι → ℝ)} (pairs : paired O Z)
    (hP : meets O Z P) : Good O univ Z P where
  pairs z hz B _ hB := pairs z hz B hB
  meets z hz B _ hB := hP z hz B hB

omit [Fintype ι] in
theorem meets_self (O : Set (Finset ι)) (Z : Finset (ι → ℝ)) : meets O Z Z :=
  fun z hz _ _ => ⟨z, hz, fun _ _ => rfl⟩

/-- A nonempty paired set of points with equal sums has at least F(m, b) points, and a
subset that meets all the classes of points agreeing outside a block has at least
half as many. -/
theorem paired_card (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (Z P : Finset (ι → ℝ))
    (s : ℝ) (sums : ∀ z ∈ Z, ∑ i, z i = s) (nonempty : Z.Nonempty)
    (pairs : paired (allBlocks ι b) Z) :
    bound (Fintype.card ι) b ≤ Z.card ∧
    (P ⊆ Z → meets (allBlocks ι b) Z P → bound (Fintype.card ι) b ≤ 2 * P.card) :=
  ⟨(good_card hb hm univ rfl Z Z s sums nonempty
      (good_univ pairs (meets_self _ Z))).1,
    fun _ hP => (good_card hb hm univ rfl Z P s sums nonempty (good_univ pairs hP)).2⟩

/-- The same for the blocks through one slot, with a power of two. -/
theorem paired_card_through (i : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι)
    (Z P : Finset (ι → ℝ)) (s : ℝ) (sums : ∀ z ∈ Z, ∑ i, z i = s) (nonempty : Z.Nonempty)
    (pairs : paired (blocksThrough i b) Z) :
    2^(Fintype.card ι - b + 1) ≤ Z.card ∧
    (P ⊆ Z → meets (blocksThrough i b) Z P → 2^(Fintype.card ι - b + 1) ≤ 2 * P.card) :=
  ⟨(good_card_through i hb hm univ (mem_univ i) rfl Z Z s sums nonempty
      (good_univ pairs (meets_self _ Z))).1,
    fun _ hP => (good_card_through i hb hm univ (mem_univ i) rfl Z P s sums nonempty
      (good_univ pairs hP)).2⟩

end ChangingBlocks
