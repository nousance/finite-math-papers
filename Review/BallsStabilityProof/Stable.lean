module

public import Review.BallsStabilityProof.Marks
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Few rows outside full blocks near the maximum -/

noncomputable section
namespace BallsStab
open Finset BallsMove
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The rows with the support of row i fill a block. -/
def Full (X : Board ι) (d : ℕ) (i : ι) : Prop := #{i' | row X i' = row X i} = d

lemma mem_row {X : Board ι} {i j : ι} : j ∈ row X i ↔ X i j = true := by simp [row]
lemma mem_col {X : Board ι} {i j : ι} : i ∈ col X j ↔ X i j = true := by simp [col]

lemma class_le {X : Board ι} {d : ℕ} (hd : 0 < d) (hX : Regular X d) (i : ι) :
    #{i' | row X i' = row X i} ≤ d := by
  have : (row X i).Nonempty := by rw [← card_pos, hX.1]; exact hd
  obtain ⟨j, hj⟩ := this
  rw [← hX.2 j]
  refine card_le_card fun i' hi' => ?_
  have := (mem_filter.mp hi').2
  rw [mem_col, ← mem_row, this]; exact hj

/-- An anchored one outside the full blocks sees a zero in its rectangle. -/
lemma hole {X : Board ι} {d : ℕ} (hd : 0 < d) (hX : Regular X d) {i j : ι} (hij : X i j = true)
    (h : ¬ Full X d i) : ∃ i' j', X i' j = true ∧ X i j' = true ∧ X i' j' = false := by
  by_contra hc
  push Not at hc
  apply h
  refine le_antisymm (class_le hd hX i) ?_
  rw [← hX.2 j]
  refine card_le_card fun i' hi' => mem_filter.mpr ⟨mem_univ _, ?_⟩
  symm
  refine eq_of_subset_of_card_le (fun j' hj' => ?_) (by rw [hX.1, hX.1])
  rw [mem_row]
  have := hc i' j' (mem_col.mp hi') (mem_row.mp hj')
  simpa using this

lemma anch (s : Finset ι) (x : ι) (m : ℕ) (hm : 1 ≤ m) (hx : x ∈ s) :
    #((s.powersetCard m).filter ({x} ⊆ ·)) = (#s - 1).choose (m - 1) := by
  simpa only [card_singleton] using card_filter_powersetCard_subset {x} s m
    (singleton_subset_iff.mpr hx) (by rw [card_singleton]; exact hm)

lemma anch2 (s : Finset ι) (x y : ι) (m : ℕ) (hm : 2 ≤ m) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    #((s.powersetCard m).filter ({x, y} ⊆ ·)) = (#s - 2).choose (m - 2) := by
  simpa only [card_pair hxy] using card_filter_powersetCard_subset {x, y} s m
    (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
    (by rw [card_pair hxy]; exact hm)

lemma sub2 (P : Finset (Finset ι)) (x y : ι) : P.filter ({x, y} ⊆ ·) ⊆ P.filter ({x} ⊆ ·) :=
  fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1,
    (by simp : ({x} : Finset ι) ⊆ {x, y}).trans (mem_filter.mp hs).2⟩

/-- Choices through a frame with a hole on one of the two solid rectangles. -/
lemma ext_hole {X : Board ι} {d : ℕ} (hd : 0 < d) (hX : Regular X d) {k l : ℕ} (hk : 2 ≤ k)
    (hl : 2 ≤ l) {a : Frame ι} (ha : framed X a) (hb : ¬ (Full X d a.1.1 ∧ Full X d a.1.2)) :
    #(extensions X k l a) + (d - 2).choose (k - 2) * (d - 1).choose (k - 1) *
        ((d - 2).choose (l - 2) * (d - 1).choose (l - 1)) ≤
      (d - 1).choose (k - 1) ^ 2 * (d - 1).choose (l - 1) ^ 2 := by
  obtain ⟨⟨r1, r2⟩, c1, c2⟩ := a
  obtain ⟨h11, h12, h21, h22⟩ := ha
  simp only at h11 h12 h21 h22 hb
  set P1 := ((col X c1).powersetCard k)
  set P2 := ((col X c2).powersetCard k)
  set P3 := ((row X r1).powersetCard l)
  set P4 := ((row X r2).powersetCard l)
  have hsub := extensions_subset_candidates X k l ((r1, r2), c1, c2)
  have hcand : #(extensionCandidates X k l ((r1, r2), c1, c2)) =
      (d - 1).choose (k - 1) ^ 2 * (d - 1).choose (l - 1) ^ 2 := by
    rw [extensionCandidates, card_product, card_product, card_product,
      anch _ _ k (by omega) (mem_col.mpr h11), anch _ _ k (by omega) (mem_col.mpr h22),
      anch _ _ l (by omega) (mem_row.mpr h11), anch _ _ l (by omega) (mem_row.mpr h22),
      hX.2, hX.2, hX.1, hX.1, pow_two, pow_two]
  have good {p : Box ι} (hp : p ∈ extensions X k l ((r1, r2), c1, c2)) : Good X p :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have main : ∃ E : Finset (Box ι), E ⊆ extensionCandidates X k l ((r1, r2), c1, c2) ∧
      Disjoint (extensions X k l ((r1, r2), c1, c2)) E ∧
      #E = (d - 2).choose (k - 2) * (d - 1).choose (k - 1) *
        ((d - 2).choose (l - 2) * (d - 1).choose (l - 1)) := by
    rcases not_and_or.mp hb with hb | hb
    · obtain ⟨i', j', e1, e2, e3⟩ := hole hd hX h11 hb
      have n1 : r1 ≠ i' := by rintro rfl; rw [e2] at e3; simp at e3
      have n2 : c1 ≠ j' := by rintro rfl; rw [e1] at e3; simp at e3
      refine ⟨(P1.filter ({r1, i'} ⊆ ·) ×ˢ P2.filter ({r2} ⊆ ·)) ×ˢ
        (P3.filter ({c1, j'} ⊆ ·) ×ˢ P4.filter ({c2} ⊆ ·)), ?_, ?_, ?_⟩
      · exact product_subset_product (product_subset_product (sub2 _ _ _) subset_rfl)
          (product_subset_product (sub2 _ _ _) subset_rfl)
      · rw [disjoint_left]
        intro p hp hE
        simp only [mem_product, mem_filter] at hE
        have := (good hp).2.2.2.2.2.2.1 i' (hE.1.1.2 (by simp)) j' (hE.2.1.2 (by simp))
        rw [e3] at this; simp at this
      · rw [card_product, card_product, card_product,
          anch2 _ _ _ k hk (mem_col.mpr h11) (mem_col.mpr e1) n1,
          anch _ _ k (by omega) (mem_col.mpr h22),
          anch2 _ _ _ l hl (mem_row.mpr h11) (mem_row.mpr e2) n2,
          anch _ _ l (by omega) (mem_row.mpr h22), hX.2, hX.2, hX.1, hX.1]
    · obtain ⟨i', j', e1, e2, e3⟩ := hole hd hX h22 hb
      have n1 : r2 ≠ i' := by rintro rfl; rw [e2] at e3; simp at e3
      have n2 : c2 ≠ j' := by rintro rfl; rw [e1] at e3; simp at e3
      refine ⟨(P1.filter ({r1} ⊆ ·) ×ˢ P2.filter ({r2, i'} ⊆ ·)) ×ˢ
        (P3.filter ({c1} ⊆ ·) ×ˢ P4.filter ({c2, j'} ⊆ ·)), ?_, ?_, ?_⟩
      · exact product_subset_product (product_subset_product subset_rfl (sub2 _ _ _))
          (product_subset_product subset_rfl (sub2 _ _ _))
      · rw [disjoint_left]
        intro p hp hE
        simp only [mem_product, mem_filter] at hE
        have := (good hp).2.2.2.2.2.2.2.2.2 i' (hE.1.2.2 (by simp)) j' (hE.2.2.2 (by simp))
        rw [e3] at this; simp at this
      · rw [card_product, card_product, card_product,
          anch2 _ _ _ k hk (mem_col.mpr h22) (mem_col.mpr e1) n1,
          anch _ _ k (by omega) (mem_col.mpr h11),
          anch2 _ _ _ l hl (mem_row.mpr h22) (mem_row.mpr e2) n2,
          anch _ _ l (by omega) (mem_row.mpr h11), hX.2, hX.2, hX.1, hX.1]
        ring
  obtain ⟨E, hE, dj, hEc⟩ := main
  rw [← hcand, ← hEc, ← card_union_of_disjoint dj]
  exact card_le_card (union_subset hsub hE)

/-- 1 if a frame has an anchor outside the full blocks. -/
def bad (X : Board ι) (d : ℕ) (a : Frame ι) : ℝ :=
  if Full X d a.1.1 ∧ Full X d a.1.2 then 0 else 1

lemma cast_choose {d k : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    ((d - 1).choose (k - 1) : ℝ) = d.choose k * k / d := by
  have := mark_factor hd (show 0 < k from hk)
  have : (d : ℝ) * (d - 1).choose (k - 1) = d.choose k * k := by exact_mod_cast this
  have : (d : ℝ) ≠ 0 := by positivity
  field_simp; linarith

lemma cast_choose2 {d k : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ((d - 2).choose (k - 2) : ℝ) = (d - 1).choose (k - 1) * ((k - 1) / (d - 1)) := by
  have h := cast_choose (d := d - 1) (k := k - 1) (by omega) (by omega)
  rw [show d - 1 - 1 = d - 2 by omega, show k - 1 - 1 = k - 2 by omega,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ d)] at h
  rw [h]; push_cast; ring

lemma ext_bound {X : Board ι} {d : ℕ} (hd : 2 ≤ d) (hX : Regular X d) {k l : ℕ} (hk : 1 ≤ k)
    (hl : 1 ≤ l) {a : Frame ι} (ha : framed X a) :
    (#(extensions X k l a) : ℝ) ≤ ((d - 1).choose (k - 1) : ℝ) ^ 2 * (d - 1).choose (l - 1) ^ 2 *
      (1 - bad X d a * (((k - 1) / (d - 1)) * ((l - 1) / (d - 1)))) := by
  have basic := (bound_extensions X d hX k l hk hl a ha).1
  have basic' : (#(extensions X k l a) : ℝ) ≤
      ((d - 1).choose (k - 1) : ℝ) ^ 2 * (d - 1).choose (l - 1) ^ 2 := by exact_mod_cast basic
  unfold bad
  split_ifs with h
  · simpa using basic'
  by_cases hk2 : 2 ≤ k
  · by_cases hl2 : 2 ≤ l
    · have e := ext_hole (by omega) hX hk2 hl2 ha h
      have e' := (Nat.cast_le (α := ℝ)).mpr e
      push_cast at e'
      rw [cast_choose2 hk2 hd, cast_choose2 hl2 hd] at e'
      linarith
    · have : l = 1 := by omega
      subst this; simpa using basic'
  · have : k = 1 := by omega
    subst this; simpa using basic'

def H (d : ℕ) : ℝ := ((2 * d).choose d : ℝ) - 1
def U (d : ℕ) : ℝ := ∑ k ∈ Icc 1 d, (d.choose k : ℝ) ^ 2 * ((k - 1) / (d - 1))

lemma H_sum (d : ℕ) : ∑ k ∈ Icc 1 d, (d.choose k : ℝ) ^ 2 = H d := by
  have h := pascal_nonempty d
  have h1 : 1 ≤ (2 * d).choose d := Nat.choose_pos (by omega)
  have := congrArg (Nat.cast (R := ℝ)) h
  rw [Nat.cast_sub h1] at this
  push_cast at this
  exact this

lemma U_eq {d : ℕ} (hd : 2 ≤ d) :
    U d = ((d / 2 - 1) * (2 * d).choose d + 1) / (d - 1) := by
  have hd' : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have full : ∑ k ∈ range (d + 1), (d.choose k : ℝ) ^ 2 = (2 * d).choose d := by
    exact_mod_cast Nat.sum_range_choose_sq d
  have refl : ∑ k ∈ range (d + 1), (k : ℝ) * (d.choose k : ℝ) ^ 2 =
      ∑ k ∈ range (d + 1), ((d : ℝ) - k) * (d.choose k : ℝ) ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := by rw [mem_range] at hk; omega
    rw [show d + 1 - 1 - k = d - k by omega, Nat.choose_symm hk', Nat.cast_sub hk']
  have half : 2 * ∑ k ∈ range (d + 1), (k : ℝ) * (d.choose k : ℝ) ^ 2 = d * (2 * d).choose d := by
    rw [two_mul]
    nth_rewrite 2 [refl]
    rw [← sum_add_distrib, ← full, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have ins : insert 0 (Icc 1 d) = range (d + 1) := by
    ext i; simp only [mem_insert, mem_Icc, mem_range]; omega
  rw [← ins, sum_insert (by simp)] at half
  have hU : U d * (d - 1) = ∑ k ∈ Icc 1 d, (k : ℝ) * (d.choose k : ℝ) ^ 2 - H d := by
    rw [← H_sum, ← sum_sub_distrib, U, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [eq_div_iff hd'.ne', hU, H]
  simp only [Nat.cast_zero, zero_mul, zero_add] at half
  linarith

lemma H_pos {d : ℕ} (hd : 0 < d) : 0 < H d := by
  have := pascal_positive hd
  unfold H
  have : 2 ≤ (2 * d).choose d := by omega
  have : (2 : ℝ) ≤ (2 * d).choose d := by exact_mod_cast this
  linarith

lemma U_ge {d : ℕ} (hd : 2 ≤ d) : H d / 5 ≤ U d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [U_eq hd, le_div_iff₀ (by linarith)]
  rcases Nat.lt_or_ge 2 d with h | h
  · have h3 : (3 : ℝ) ≤ d := by exact_mod_cast h
    have := H_pos (show 0 < d by omega)
    unfold H at *
    nlinarith
  · obtain rfl : d = 2 := by omega
    have : (2 * 2).choose 2 = 6 := by decide
    unfold H; rw [this]; norm_num

/-- The marked count with the loss at every frame outside the full blocks. -/
lemma count_loss {X : Board ι} {d : ℕ} (hd : 2 ≤ d) (hX : Regular X d) :
    (d : ℝ) ^ 4 * #(boxes X) ≤ ∑ a ∈ frames X, (H d ^ 2 - bad X d a * U d ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have key (k : ℕ) (hk : k ∈ Icc 1 d) (l : ℕ) (hl : l ∈ Icc 1 d) :
      (d : ℝ) ^ 4 * #(sized X k l) ≤ ∑ a ∈ frames X, ((d.choose k : ℝ) ^ 2 * d.choose l ^ 2 -
        bad X d a * (((d.choose k : ℝ) ^ 2 * ((k - 1) / (d - 1))) *
          ((d.choose l : ℝ) ^ 2 * ((l - 1) / (d - 1))))) := by
    have hk1 := (mem_Icc.mp hk).1
    have hl1 := (mem_Icc.mp hl).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    have m := congrArg (Nat.cast (R := ℝ)) (marking X k l)
    push_cast at m
    have b := sum_le_sum fun a (ha : a ∈ frames X) =>
      ext_bound hd hX hk1 hl1 (mem_filter.mp ha).2
    rw [← m, cast_choose hk1 (by omega), cast_choose hl1 (by omega)] at b
    have e : (d : ℝ) ^ 4 * #(sized X k l) =
        (d ^ 4 / (k ^ 2 * l ^ 2)) * (#(sized X k l) * k ^ 2 * l ^ 2) := by field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    field_simp
  rw [sum_sized X d hX]
  push_cast
  rw [mul_sum]
  simp_rw [mul_sum]
  refine (sum_le_sum fun k hk => sum_le_sum fun l hl => key k hk l hl).trans (le_of_eq ?_)
  have e (a : Frame ι) : H d ^ 2 - bad X d a * U d ^ 2 =
      ∑ k ∈ Icc 1 d, ∑ l ∈ Icc 1 d, ((d.choose k : ℝ) ^ 2 * d.choose l ^ 2 -
        bad X d a * (((d.choose k : ℝ) ^ 2 * ((k - 1) / (d - 1))) *
          ((d.choose l : ℝ) ^ 2 * ((l - 1) / (d - 1))))) := by
    simp only [sum_sub_distrib]
    rw [← H_sum, U, sq (∑ k ∈ Icc 1 d, (d.choose k : ℝ) ^ 2), sum_mul_sum,
      sq (∑ k ∈ Icc 1 d, (d.choose k : ℝ) ^ 2 * ((k - 1) / (d - 1))), sum_mul_sum, mul_sum]
    simp_rw [mul_sum]
  refine Eq.symm ((sum_congr rfl fun a _ => e a).trans ?_)
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

/-- Frames with both anchors in full blocks. -/
lemma good_frames {X : Board ι} {d : ℕ} (hX : Regular X d) :
    #{a ∈ frames X | Full X d a.1.1 ∧ Full X d a.1.2} ≤
      #{i | Full X d i} * (#{i | Full X d i} - d) * d ^ 2 := by
  set M : Finset ι := {i | Full X d i}
  have cls (i : ι) (hi : i ∈ M) : #{i' ∈ M | row X i' ≠ row X i} = #M - d := by
    have e : {i' ∈ M | row X i' ≠ row X i} = M \ ({i' | row X i' = row X i} : Finset ι) := by
      ext i'; simp
    have f : #{i' | row X i' = row X i} = d := (mem_filter.mp hi).2
    rw [e, card_sdiff_of_subset, f]
    intro i' hi'
    have h := (mem_filter.mp hi').2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold Full; rw [h]; exact f
  have sub : {a ∈ frames X | Full X d a.1.1 ∧ Full X d a.1.2} ⊆
      M.biUnion fun i => {i' ∈ M | row X i' ≠ row X i}.biUnion fun i' =>
        ({(i, i')} : Finset (ι × ι)) ×ˢ (row X i ×ˢ row X i') := by
    rintro ⟨⟨i, i'⟩, j, j'⟩ h
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp h
    obtain ⟨f1, f2, f3, f4⟩ := (mem_filter.mp h1).2
    simp only [mem_biUnion]
    refine ⟨i, by simpa [M] using h2, i', mem_filter.mpr ⟨by simpa [M] using h3, fun e => ?_⟩, ?_⟩
    · have : j ∈ row X i' := by rw [e, mem_row]; exact f1
      rw [mem_row] at this
      simp only at f3
      rw [f3] at this; simp at this
    · simp only [mem_product, mem_singleton, true_and]
      exact ⟨mem_row.mpr f1, mem_row.mpr f4⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [mul_assoc, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => card_biUnion_le.trans ?_
  rw [← cls i hi, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i' _ => ?_
  rw [card_product, card_product, card_singleton, hX.1, hX.1, one_mul, sq]

theorem stable (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : (1 - δ) * (Fintype.card ι * (Fintype.card ι - d) / (2 * d ^ 2) * H d ^ 2) ≤
      #(changes X d)) :
    (#{i | ¬ Full X d i} : ℝ) ≤ 25 * δ * Fintype.card ι := by
  set n := Fintype.card ι with hn
  have comp : #{i | Full X d i} + #{i | ¬ Full X d i} = n := by
    rw [card_filter_add_card_filter_not, card_univ]
  set m := #{i | Full X d i}
  have trivial_case : (∀ i, Full X d i) → (#{i | ¬ Full X d i} : ℝ) ≤ 25 * δ * n := by
    intro h
    have : ({i | ¬ Full X d i} : Finset ι) = ∅ := by ext i; simp [h i]
    rw [this]; simp; positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact trivial_case fun i => (hι.false i).elim
  have i₀ : ι := Classical.arbitrary ι
  have hdn : d ≤ n := by rw [← hX.1 i₀]; exact card_le_univ _
  rcases Nat.lt_or_ge d 2 with h1 | hd2
  · obtain rfl : d = 1 := by omega
    refine trivial_case fun i => le_antisymm (class_le hd hX i) ?_
    exact card_pos.mpr ⟨i, by simp⟩
  rcases Nat.eq_or_lt_of_le hdn with he | hlt
  · refine trivial_case fun i => ?_
    have all (i : ι) : row X i = univ := by
      rw [← card_eq_iff_eq_univ, hX.1 i, he]
    unfold Full
    rw [filter_true_of_mem (fun i' _ => by rw [all, all]), card_univ]; exact he.symm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : (0 : ℝ) < n - d := by
    have : (d : ℝ) < n := by exact_mod_cast hlt
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have dbl := double_count X d (update_mem X d hX) (represents X d hX)
  have loss := count_loss hd2 hX
  rw [dbl] at loss
  have hF : (#(frames X) : ℝ) ≤ n * d ^ 2 * (n - d) := by
    have := (Nat.cast_le (α := ℝ)).mpr (bound_frames X d hX).1
    rw [← hn] at this
    push_cast [Nat.cast_sub hdn] at this
    exact this
  have hG := good_frames hX
  have hG' : (#{a ∈ frames X | Full X d a.1.1 ∧ Full X d a.1.2} : ℝ) ≤ m * (n - d) * d ^ 2 := by
    have : m * (m - d) * d ^ 2 ≤ m * (n - d) * d ^ 2 := by gcongr; omega
    have := (Nat.cast_le (α := ℝ)).mpr (hG.trans this)
    push_cast [Nat.cast_sub hdn] at this
    exact this
  have hbad : ∑ a ∈ frames X, bad X d a =
      #(frames X) - #{a ∈ frames X | Full X d a.1.1 ∧ Full X d a.1.2} := by
    have e (a : Frame ι) : bad X d a = 1 - if Full X d a.1.1 ∧ Full X d a.1.2 then 1 else 0 := by
      unfold bad; split_ifs <;> norm_num
    simp_rw [e]
    rw [sum_sub_distrib, sum_boole]; simp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, hbad] at loss
  have hU := U_ge hd2
  have hH := H_pos hd
  have hU0 : 0 < U d := by linarith
  -- U is a part of H
  have hUH : U d ^ 2 ≤ H d ^ 2 := by
    refine pow_le_pow_left₀ hU0.le ?_ 2
    rw [← H_sum, U]
    refine sum_le_sum fun k hk => ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    rw [div_le_one (by linarith)]
    have : (k : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hk).2
    linarith
  set F : ℝ := (#(frames X) : ℝ)
  set G : ℝ := (#{a ∈ frames X | Full X d a.1.1 ∧ Full X d a.1.2} : ℝ)
  set c : ℝ := (#(changes X d) : ℝ) with hc
  have h2 : (1 - δ) * (n * (n - d) * H d ^ 2) ≤ 2 * d ^ 2 * c := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * d ^ 2)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have l1 : (d : ℝ) ^ 4 * (2 * c) ≤ n * d ^ 2 * (n - d) * (H d ^ 2 - U d ^ 2) +
      m * (n - d) * d ^ 2 * U d ^ 2 := by
    push_cast at loss
    have x1 := mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr hUH)
    have x2 := mul_le_mul_of_nonneg_right hG' (sq_nonneg (U d))
    nlinarith
  have l2 : 2 * (d : ℝ) ^ 2 * c ≤ (n - d) * (n * (H d ^ 2 - U d ^ 2) + m * U d ^ 2) := by
    have hp : (0 : ℝ) < d ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    linarith
  have l3 : ((n : ℝ) - m) * U d ^ 2 ≤ δ * n * H d ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hq
    linarith
  have l4 : H d ^ 2 ≤ 25 * U d ^ 2 := by nlinarith
  have l5 : ((n : ℝ) - m) * U d ^ 2 ≤ 25 * δ * n * U d ^ 2 := by
    refine l3.trans ?_
    have := mul_le_mul_of_nonneg_left l4 (by positivity : 0 ≤ δ * n)
    linarith
  have l6 := le_of_mul_le_mul_right l5 (by positivity)
  have : ((m : ℝ) + #{i | ¬ Full X d i}) = n := by exact_mod_cast comp
  linarith

/-- A full row is a row of an all-one block of side d. -/
lemma full_iff {X : Board ι} {d : ℕ} (hd : 0 < d) (hX : Regular X d) (i : ι) :
    Full X d i ↔ ∃ I J : Finset ι, #I = d ∧ #J = d ∧ i ∈ I ∧ ∀ i' ∈ I, ∀ j ∈ J, X i' j = true := by
  constructor
  · intro h
    refine ⟨_, row X i, h, hX.1 i, by simp, fun i' hi' j hj => ?_⟩
    rw [← mem_row, (mem_filter.mp hi').2]; exact hj
  · rintro ⟨I, J, hI, hJ, hi, h⟩
    have e (i' : ι) (hi' : i' ∈ I) : J = row X i' :=
      eq_of_subset_of_card_le (fun j hj => mem_row.mpr (h i' hi' j hj)) (by rw [hX.1, hJ])
    refine le_antisymm (class_le hd hX i) ?_
    rw [← hI]
    exact card_le_card fun i' hi' => mem_filter.mpr ⟨mem_univ _, by rw [← e i' hi', ← e i hi]⟩

end BallsStab
