module

public import Review.CubeSectionThresholdProof.OrderBound
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Numbers with few binary ones (Lemma 12.1)

Adding a power `2^(-j)` raises the number of binary ones by at most one. The level of `x` is the `m` with
`2^(-m) ≤ x < 2^(1-m)`. For `x ∈ B_T` it is the place of the first binary one. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionOrderType.Rank

open Finset Ordinal
open scoped Classical

/-- `x` is a sum of `2^(-i)` over at most `T` different `i`. -/
def Few (T : ℕ) (x : ℝ) : Prop := ∃ S : Finset ℕ, #S ≤ T ∧ x = ∑ i ∈ S, (1/2 : ℝ)^i

lemma half_pos (i : ℕ) : (0:ℝ) < (1/2)^i := by positivity

lemma sum_nonneg' (S : Finset ℕ) : (0:ℝ) ≤ ∑ i ∈ S, (1/2 : ℝ)^i :=
  sum_nonneg fun i _ => (half_pos i).le

/-- Adding one power raises the number of ones by at most one. -/
lemma Few.add_pow {T : ℕ} {x : ℝ} (h : Few T x) (j : ℕ) (hx : x + (1/2)^j ≤ 1) :
    Few (T+1) (x + (1/2)^j) := by
  obtain ⟨S, hS, rfl⟩ := h
  induction j generalizing S T with
  | zero =>
    have h0 : 0 ∉ S := by
      intro h0
      have := single_le_sum (f := fun i => (1/2 : ℝ)^i) (fun i _ => (half_pos i).le) h0
      simp only [pow_zero] at this hx
      linarith
    exact ⟨insert 0 S, (card_insert_le _ _).trans (by omega), by rw [sum_insert h0, add_comm]⟩
  | succ j ih =>
    by_cases hj : j+1 ∈ S
    · have e : ∑ i ∈ S, (1/2 : ℝ)^i + (1/2)^(j+1) = ∑ i ∈ S.erase (j+1), (1/2 : ℝ)^i + (1/2)^j := by
        rw [← sum_erase_add _ _ hj]
        ring
      rw [e] at hx ⊢
      exact ih _ (((card_erase_le).trans hS)) hx
    · exact ⟨insert (j+1) S, (card_insert_le _ _).trans (by omega), by rw [sum_insert hj, add_comm]⟩

/-- A sum of at most `T` powers with repetitions that is at most one has at most `T` ones. -/
lemma few_list (E : List ℕ) (h : (E.map ((1/2 : ℝ) ^ ·)).sum ≤ 1) :
    Few E.length (E.map ((1/2 : ℝ) ^ ·)).sum := by
  induction E with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, add_comm] at h ⊢
    exact (ih (by linarith [half_pos e])).add_pow e h

lemma list_pos (E : List ℕ) (h : 1 ≤ E.length) : 0 < (E.map ((1/2 : ℝ) ^ ·)).sum := by
  refine List.sum_pos _ ?_ ?_
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact half_pos i
  · intro h0
    rw [List.map_eq_nil_iff] at h0
    simp [h0] at h

lemma list_mem {T : ℕ} (E : List ℕ) (h1 : 1 ≤ E.length) (hT : E.length ≤ T)
    (h : (E.map ((1/2 : ℝ) ^ ·)).sum ≤ 1) : (E.map ((1/2 : ℝ) ^ ·)).sum ∈ fewOnes T := by
  obtain ⟨S, hS, he⟩ := few_list E h
  exact ⟨list_pos E h1, h, S, hS.trans hT, he⟩

/-! ## The level -/

/-- The least `m` with `2^(-m) ≤ x`. -/
def level (x : ℝ) : ℕ := sInf {m : ℕ | (1/2 : ℝ)^m ≤ x}

lemma level_set {x : ℝ} (hx : 0 < x) : {m : ℕ | (1/2 : ℝ)^m ≤ x}.Nonempty := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx (show (1/2 : ℝ) < 1 by norm_num)
  exact ⟨m, hm.le⟩

lemma level_le {x : ℝ} (hx : 0 < x) : (1/2 : ℝ)^level x ≤ x := Nat.sInf_mem (level_set hx)

lemma level_min {x : ℝ} {m : ℕ} (h : (1/2 : ℝ)^m ≤ x) : level x ≤ m := Nat.sInf_le h

lemma level_anti {x y : ℝ} (hx : 0 < x) (h : x < y) : level y ≤ level x :=
  level_min ((level_le hx).trans h.le)

/-- Powers at places after `m` have sum below `2^(-m)`. -/
lemma tail_lt (S : Finset ℕ) (m : ℕ) (h : ∀ i ∈ S, m < i) : ∑ i ∈ S, (1/2 : ℝ)^i < (1/2)^m := by
  have hs : ∀ n, ∑ i ∈ Ioc m (m+n), (1/2 : ℝ)^i = (1/2)^m - (1/2)^(m+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, sum_Ioc_succ_top (by omega), ih]
      ring
  have hsub : S ⊆ Ioc m (m + S.sup id) := fun i hi =>
    mem_Ioc.mpr ⟨h i hi, (le_sup (f := id) hi).trans (Nat.le_add_left _ _)⟩
  have := sum_le_sum_of_subset_of_nonneg (f := fun i => (1/2 : ℝ)^i) hsub
    fun i _ _ => (half_pos i).le
  rw [hs] at this
  linarith [half_pos (m + S.sup id)]

/-- The level of a number with finite expansion is the place of its first one. -/
lemma level_mem {S : Finset ℕ} (h : 0 < ∑ i ∈ S, (1/2 : ℝ)^i) :
    level (∑ i ∈ S, (1/2 : ℝ)^i) ∈ S := by
  have hS : S.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, sum_empty] at h
    exact h.false
  have hm := S.min'_mem hS
  have h1 : level (∑ i ∈ S, (1/2 : ℝ)^i) ≤ S.min' hS :=
    level_min (single_le_sum (f := fun i => (1/2 : ℝ)^i) (fun i _ => (half_pos i).le) hm)
  rcases h1.eq_or_lt with he | hlt
  · rw [he]; exact hm
  · exact absurd (level_le h) (not_le.mpr (tail_lt S _ fun i hi => hlt.trans_le (S.min'_le i hi)))

/-- Without its first one, a number of `B_(T+1)` is `0` or lies in `B_T`. -/
lemma remove_first {T : ℕ} {x : ℝ} (h : x ∈ fewOnes (T+1)) (hx : (1/2 : ℝ)^level x < x) :
    x - (1/2)^level x ∈ fewOnes T := by
  obtain ⟨h0, h1, S, hS, rfl⟩ := h
  have hm := level_mem h0
  refine ⟨sub_pos.mpr hx, by linarith [half_pos (level (∑ i ∈ S, (1/2 : ℝ)^i))],
    S.erase (level (∑ i ∈ S, (1/2 : ℝ)^i)), ?_, ?_⟩
  · rw [card_erase_of_mem hm]; omega
  · rw [sum_erase_eq_sub hm]

/-! ## The order type -/

/-- `B_T` has order type at most `ω^T`. -/
theorem fewOnes_bounded (T : ℕ) : Bounded (fewOnes T) (ω ^ (T : Ordinal.{0})) := by
  induction T with
  | zero =>
    have hn : ∀ x, x ∉ fewOnes 0 := by
      rintro x ⟨h0, -, S, hS, rfl⟩
      rw [card_eq_zero.mp (Nat.le_zero.mp hS), sum_empty] at h0
      exact h0.false
    exact ⟨fun _ => 0, fun x hx => absurd hx (hn x), fun x hx => absurd hx (hn x)⟩
  | succ T ih =>
    obtain ⟨f, hf, hb⟩ := ih
    have hlt : ω ^ (T : Ordinal.{0}) < ω ^ ((T+1 : ℕ) : Ordinal.{0}) :=
      (opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast Nat.lt_succ_self T)
    have h1 : (1 : Ordinal.{0}) < ω ^ ((T+1 : ℕ) : Ordinal.{0}) :=
      (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)).trans_lt hlt
    refine Bounded.glue (X := fewOnes (T+1)) level (fun x hx y _ h => level_anti hx.1 h)
      (o := fun _ => ω ^ (T : Ordinal.{0}) + 1) (fun m => ?_)
      (fun n => (partialSum_lt (fun _ => isPrincipal_add_omega0_opow _ hlt h1) n).le)
    refine ⟨fun x => if (1/2 : ℝ)^m < x then f (x - (1/2)^m) else ω ^ (T : Ordinal.{0}), ?_, ?_⟩
    · rintro x ⟨hx, hxm⟩ y ⟨hy, rfl⟩ hxy
      have hxl := level_le hx.1
      rw [hxm] at hxl
      have hy' := hxl.trans_lt hxy
      have hyT := remove_first hy hy'
      change (if (1/2 : ℝ)^level y < y then f (y - (1/2)^level y) else ω ^ (T : Ordinal.{0})) <
        (if (1/2 : ℝ)^level y < x then f (x - (1/2)^level y) else ω ^ (T : Ordinal.{0}))
      rw [ite_eq_left hy']
      split
      next h =>
        rw [← hxm] at h
        have hxT := remove_first hx h
        rw [hxm] at hxT
        exact hf hxT hyT (by linarith)
      next => exact hb _ hyT
    · rintro x ⟨hx, rfl⟩
      change (if (1/2 : ℝ)^level x < x then f (x - (1/2)^level x) else ω ^ (T : Ordinal.{0})) < _
      split
      next h => exact (hb _ (remove_first hx h)).trans_le le_self_add
      next => exact Order.lt_add_one_iff.mpr le_rfl

/-- Lemma 12.1, the statement `weight_type`. -/
theorem weight_type (T : ℕ) :
    (∀ E : List ℕ, 1 ≤ E.length → E.length ≤ T → (E.map ((1/2 : ℝ) ^ ·)).sum ≤ 1 →
      (E.map ((1/2 : ℝ) ^ ·)).sum ∈ fewOnes T) ∧
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ fewOnes T) ∧
    ∃ o ≤ (ω ^ (T : Ordinal.{0}) : Ordinal.{0}), Nonempty (OrderDual (fewOnes T) ≃o Set.Iio o) :=
  ⟨list_mem, (fewOnes_bounded T).no_sequence, (fewOnes_bounded T).iso⟩

end FiniteMath.Verification.CubeSectionOrderType.Rank
