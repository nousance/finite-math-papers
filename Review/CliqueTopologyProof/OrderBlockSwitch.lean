module

public import Review.CliqueTopologyProof.OrderBlock
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-! # One bit of a block

The selectors that one data point sees write its data bits as the digits of a binary number. So one
bit changes the number of antichains by a power of two, up to larger powers. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {C X : Type} {ℓ t g : ℕ}

/-! ## The sum over the selectors of one data point -/

theorem off_empty : off t ∅ = 2*t-1 := by simp [off]

theorem off_insert {a : ℕ} {J : Finset ℕ} (ha : a ≤ 2*t-1) (h : ∀ i ∈ J, a < i) :
    off t (insert a J) = a := by
  have e : ({j ∈ range (2*t-1) | ∀ i ∈ insert a J, j < i} : Finset ℕ) = range a := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, forall_eq_or_imp]
    exact ⟨fun h => h.2.1, fun hj => ⟨by omega, hj, fun i hi => hj.trans (h i hi)⟩⟩
  unfold off
  rw [e, card_range]

/-- The sum over the subsets of an increasing sequence of selectors. -/
theorem subsets_sum (n : ℕ) (a : ℕ → ℕ) (mono : ∀ i j, i < j → j < n → a i < a j)
    (le : ∀ i < n, a i ≤ 2*t-1) :
    ∑ J ∈ ((range n).image a).powerset, 2^off t J =
      2^(2*t-1) + ∑ i ∈ range n, 2^a i * 2^(n-1-i) := by
  induction n generalizing a with
  | zero => simp [off_empty]
  | succ n ih =>
    have e : (range (n+1)).image a = insert (a 0) ((range n).image fun i => a (i+1)) := by
      ext x
      simp only [mem_image, mem_range, mem_insert]
      constructor
      · rintro ⟨_ | i, hi, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨i, by omega, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨i+1, by omega, rfl⟩
    have first : ∀ x ∈ (range n).image (fun i => a (i+1)), a 0 < x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mono 0 (i+1) (by omega) (by have := mem_range.mp hi; omega)
    have size : #((range n).image fun i => a (i+1)) = n := by
      rw [card_image_of_injOn, card_range]
      intro i hi j hj h
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (mono (i+1) (j+1) (by omega) (by omega)).ne
      · exact h'
      · exact absurd h (mono (j+1) (i+1) (by omega) (by omega)).ne'
    rw [e, sum_powerset_insert fun h => (first _ h).false,
      ih (fun i => a (i+1)) (fun i j hij hj => mono _ _ (by omega) (by omega))
        (fun i hi => le _ (by omega)), sum_range_succ', add_assoc]
    congr 2
    · refine sum_congr rfl fun i _ => ?_
      congr 2
      omega
    · rw [sum_congr rfl fun J hJ => by
        rw [off_insert (le 0 (by omega)) fun i hi => first i (mem_powerset.mp hJ hi)],
        sum_const, card_powerset, size, smul_eq_mul, mul_comm]
      congr 2

/-- The digits written by the data bits of one address. -/
theorem written (c : ℕ → ℕ → Bool) (r : ℕ) :
    ∑ J ∈ (selectors t c r).powerset, 2^off t J =
      2^(2*t-1) + ∑ i ∈ range t, 2^(2*i + (c i r).toNat) * 2^(t-1-i) := by
  refine subsets_sum t _ (fun i j hij _ => ?_) fun i hi => ?_
  · have := Bool.toNat_le (c i r)
    omega
  · have := Bool.toNat_le (c i r)
    omega

theorem written_switch {c c' : ℕ → ℕ → Bool} {i r : ℕ} (hi : i < t) (zero : c i r = false)
    (one : c' i r = true) (others : ∀ i' r', (i', r') ≠ (i, r) → c' i' r' = c i' r') :
    ∑ J ∈ (selectors t c' r).powerset, 2^off t J =
      ∑ J ∈ (selectors t c r).powerset, 2^off t J + 2^(t-1+i) := by
  rw [written, written, ← add_sum_erase _ _ (mem_range.mpr hi),
    ← add_sum_erase (range t) (fun i => 2^(2*i + (c i r).toNat) * 2^(t-1-i)) (mem_range.mpr hi),
    zero, one]
  have rest : ∑ j ∈ (range t).erase i, 2^(2*j + (c' j r).toNat) * 2^(t-1-j) =
      ∑ j ∈ (range t).erase i, 2^(2*j + (c j r).toNat) * 2^(t-1-j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [others j r fun e => (mem_erase.mp hj).1 (Prod.ext_iff.mp e).1]
  have e1 : 2^(2*i + true.toNat) * 2^(t-1-i) = 2^(t-1+i) + 2^(t-1+i) := by
    rw [← pow_add, ← mul_two, ← pow_succ]
    congr 1
    simp only [Bool.toNat_true]
    omega
  have e2 : 2^(2*i + false.toNat) * 2^(t-1-i) = 2^(t-1+i) := by
    rw [← pow_add]
    congr 1
    simp only [Bool.toNat_false]
    omega
  rw [rest, e1, e2]
  omega

/-! ## The sum over all sets of points -/

theorem modEq_sum {α : Type*} {s : Finset α} {f f' : α → ℕ} {m : ℕ}
    (h : ∀ a ∈ s, f a ≡ f' a [MOD m]) : ∑ a ∈ s, f a ≡ ∑ a ∈ s, f' a [MOD m] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h _ (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem selectors_sub (c : ℕ → ℕ → Bool) (r : ℕ) : selectors t c r ⊆ range (2*t) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  have := Bool.toNat_le (c i r)
  exact mem_range.mpr (by omega)

/-- The terms of an address. -/
theorem address_terms (h : ℕ) (c : ℕ → ℕ → Bool) (hℓ : 1 ≤ ℓ) (room : ℓ ≤ 2^g) {r : ℕ}
    (hr : r < 2^ℓ) : ∑ J ∈ (range (2*t)).powerset, 2^seen h t c (address ℓ g r) J =
      2^(h + t*(r+2*g+2)) * (∑ J ∈ (range (2*t)).powerset, 2^off t J +
        ∑ J ∈ (selectors t c r).powerset, 2^off t J) := by
  have one (J : Finset ℕ) : inside t c (address ℓ g r) J = if J ⊆ selectors t c r then 1 else 0 := by
    unfold inside
    split
    · rename_i hJ
      refine card_eq_one.mpr ⟨r, ?_⟩
      ext r'
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hr', hs, -⟩
        exact (address_apart hℓ room hr hr' hs).symm
      · rintro rfl
        exact ⟨hr, Subset.refl _, hJ⟩
    · rename_i hJ
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun r' hr' h => hJ ?_)
      rw [address_apart hℓ room hr (mem_range.mp hr') h.1]
      exact h.2
  have term (J : Finset ℕ) : 2^seen h t c (address ℓ g r) J =
      2^(h + t*(r+2*g+2)) * 2^off t J +
        if J ⊆ selectors t c r then 2^(h + t*(r+2*g+2)) * 2^off t J else 0 := by
    unfold seen
    rw [one, missing_weight hℓ hr, ← pow_add]
    split
    · rw [← mul_two, ← pow_succ]
      congr 1
      omega
    · rw [add_zero, add_zero]
      congr 1
      omega
  have same : (range (2*t)).powerset.filter (· ⊆ selectors t c r) = (selectors t c r).powerset := by
    ext J
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (selectors_sub c r), h⟩⟩
  rw [sum_congr rfl fun J _ => term J, sum_add_distrib, ← sum_filter, same, ← mul_sum, ← mul_sum,
    ← mul_add]

/-- One bit changes the sum over all sets by a power of two, up to multiples of the next one. -/
theorem all_switch (h : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g) {c c' : ℕ → ℕ → Bool}
    {i r : ℕ} (hi : i < t) (hr : r < 2^ℓ) (zero : c i r = false) (one : c' i r = true)
    (others : ∀ i' r', (i', r') ≠ (i, r) → c' i' r' = c i' r') :
    blockAll h ℓ t g c' ≡ blockAll h ℓ t g c + 2^(h + t*(2*g+3) - 1 + t*r + i)
      [MOD 2^(h + t*(2*g+3) - 1 + t*r + i + 1)] := by
  have place : h + t*(2*g+3) - 1 + t*r + i = h + t*(r+2*g+2) + (t-1+i) := by
    have e : t*(2*g+3) + t*r = t*(r+2*g+2) + t := by ring
    have : t ≤ t*(2*g+3) := Nat.le_mul_of_pos_right t (by omega)
    omega
  rw [place]
  unfold blockAll
  rw [← add_sum_erase _ _ (mem_univ (address ℓ g r)),
    ← add_sum_erase univ (fun A => ∑ J ∈ (range (2*t)).powerset, 2^seen h t c A J)
      (mem_univ (address ℓ g r)), address_terms h c' hℓ room hr, address_terms h c hℓ room hr,
    written_switch hi zero one others]
  have split : 2^(h + t*(r+2*g+2)) * (∑ J ∈ (range (2*t)).powerset, 2^off t J +
        (∑ J ∈ (selectors t c r).powerset, 2^off t J + 2^(t-1+i))) =
      2^(h + t*(r+2*g+2)) * (∑ J ∈ (range (2*t)).powerset, 2^off t J +
        ∑ J ∈ (selectors t c r).powerset, 2^off t J) + 2^(h + t*(r+2*g+2) + (t-1+i)) := by
    rw [pow_add 2 (h + t*(r+2*g+2)) (t-1+i)]
    ring
  rw [split, add_right_comm _ (∑ A ∈ univ.erase _, _) _]
  refine Nat.ModEq.add_left _ (modEq_sum fun A hA => modEq_sum fun J hJ => ?_)
  have hne : A ≠ address ℓ g r := (mem_erase.mp hA).1
  by_cases hAJ : A ⊆ address ℓ g r ∧ J.Nonempty
  · have big := missing_proper (t := t) hℓ hr (hAJ.1.ssubset_of_ne hne)
    have zero' (c : ℕ → ℕ → Bool) :
        2^seen h t c A J ≡ 0 [MOD 2^(h + t*(r+2*g+2) + (t-1+i) + 1)] := by
      refine Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 ?_)
      unfold seen
      omega
    exact (zero' c').trans (zero' c).symm
  · have same : inside t c' A J = inside t c A J := by
      unfold inside
      congr 1
      refine filter_congr fun r' hr' => and_congr_right fun hs => ?_
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · simp
      · have hrr : r' ≠ r := by
          rintro rfl
          exact hAJ ⟨hs, hJ⟩
        have : selectors t c' r' = selectors t c r' :=
          image_congr fun j _ => by
            rw [others j r' fun e => hrr (Prod.ext_iff.mp e).2]
        rw [this]
    unfold seen
    rw [same]

/-! ## The number of antichains -/

/-- Two frames that differ only in what the points of one level see. -/
theorem Frame.one_level [Fintype C] [Fintype X] {F F' : Frame C X} (levels : F.level = F'.level)
    (x : X) (rest : ∀ y ∉ F.same x, F.sees y = F'.sees y) :
    F'.count + F.part (F.same x) = F.count + F'.part (F.same x) := by
  have same : F'.same = F.same := by
    ext y z
    rw [F.mem_same, F'.mem_same, levels]
  have hx : F.same x ∈ univ.image F.same := mem_image_of_mem _ (mem_univ x)
  unfold count meeting
  rw [same, ← add_sum_erase _ _ hx, ← add_sum_erase _ F.part hx]
  have : ∑ R ∈ (univ.image F.same).erase (F.same x), F'.part R =
      ∑ R ∈ (univ.image F.same).erase (F.same x), F.part R := by
    refine sum_congr rfl fun R hR => sum_congr rfl fun S hS => ?_
    obtain ⟨hne, hR⟩ := mem_erase.mp hR
    obtain ⟨z, -, rfl⟩ := mem_image.mp hR
    congr 2
    ext c
    rw [mem_common, mem_common]
    refine forall₂_congr fun y hy => ?_
    rw [rest y fun h => hne ?_]
    have h1 := F.mem_same.mp (mem_powerset.mp (mem_filter.mp hS).1 hy)
    ext w
    rw [mem_same, mem_same, ← h1, F.mem_same.mp h]
  rw [this]
  omega

/-- The lemma on one bit, as in the paper. -/
theorem order_switch [Fintype C] [Fintype X] (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g)
    {F F' : Frame C X} {h : ℕ} {group : C → Group ℓ t g} {at_ : Block ℓ t g → X}
    {c c' : ℕ → ℕ → Bool} (block : IsBlock F h group at_ c) (block' : IsBlock F' h group at_ c')
    (levels : F.level = F'.level) (rest : ∀ x ∉ Set.range at_, F.sees x = F'.sees x)
    {i r : ℕ} (hi : i < t) (hr : r < 2^ℓ) (zero : c i r = false) (one : c' i r = true)
    (others : ∀ i' r', (i', r') ≠ (i, r) → c' i' r' = c i' r') :
    let p := h + t*(2*g+3) - 1 + t*r + i
    F'.count ≡ F.count + 2^p [MOD 2^(p+1)] := by
  intro p
  let o : Block ℓ t g := .inl (.inl true)
  have h1 := F.one_level levels (at_ o) fun y hy => rest y fun hy' =>
    hy (F.mem_same.mpr ((block.2.2.1 o y).mpr hy'))
  rw [same_eq block o] at h1
  have h2 := block_part block
  have h3 := block_part block'
  have h4 := all_switch h hℓ ht room hi hr zero one others
  refine Nat.ModEq.add_right_cancel' (blockAll h ℓ t g c) ?_
  have h5 : F'.count + blockAll h ℓ t g c = F.count + blockAll h ℓ t g c' := by omega
  have h6 : F.count + 2^p + blockAll h ℓ t g c = F.count + (blockAll h ℓ t g c + 2^p) := by omega
  rw [h5, h6]
  exact Nat.ModEq.add_left _ h4

end CliqueTopology
