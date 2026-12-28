module

public import Review.ExpansionProof.LinkUnique
public import Review.ExpansionProof.LinkTopUniform

@[expose] public section

/-! # Selected subfamilies and the probability of an equality configuration -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Expansion Finset Filter
open scoped Classical

variable {m n k : ℕ} {F A : Finset (Core.Space m)} {G B : Finset (Core.Space n)}

private theorem rowCount_diff (hf : F ⊆ A) (x : Sample m n) :
    rowCount (A \ F) x + rowCount F x = rowCount A x := by
  have h : (A \ F).filter (fun V => occurs V x) =
      A.filter (fun V => occurs V x) \ F.filter (fun V => occurs V x) := by
    ext V
    simp
    tauto
  unfold rowCount
  rw [h]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ hf)

private theorem given_mono (point : Bool) (k : ℕ) {E H : Sample m n → Prop}
    (h : ∀ x, E x → H x) : givenRowRank point k E ≤ givenRowRank point k H :=
  div_le_div_of_nonneg_right
    (prob_mono le_rfl (by norm_num) (by norm_num) fun x hx => ⟨hx.1,h x hx.2⟩)
    (prob_nonneg le_rfl (by norm_num) (by norm_num) _)

/-- The same bound holds if we ask only for occurrence, allowing
extra witnesses and arbitrary deeper deficiency in the tail case. -/
theorem selected_error (point : Bool) (z : ℝ)
    (hkm : k < m) (hmn : m ≤ n)
    (h : ∀ F G, F ⊆ Partition.family m k → G ⊆ colList m n k →
      |givenRowRank point k (onlyOne k F G) -
        ((F.card : ℝ) + G.card) / number m n k| ≤ z)
    (hf : F ⊆ Partition.family m k) (hg : G ⊆ colList m n k) :
    |givenRowRank point k (fun x => 0 < countBoth F G x) -
      ((F.card : ℝ) + G.card) / number m n k| ≤ z := by
  rw [abs_le]
  constructor
  · have hle := given_mono point k (E := onlyOne k F G)
      (H := fun x => 0 < countBoth F G x) fun _ hx => (show 0 < (1:ℕ) by decide).trans_eq hx.2.2.symm
    exact (abs_le.mp (h F G hf hg)).1.trans (sub_le_sub hle le_rfl)
  · let R := Partition.family m k \ F
    let C := colList m n k \ G
    have hC := (abs_le.mp (h R C sdiff_subset sdiff_subset)).1
    have hle : givenRowRank point k (onlyOne k R C) ≤
        givenRowRank point k (fun x => ¬ 0 < countBoth F G x) := by
      apply given_mono
      intro x hx
      have hR := rowCount_diff hf x
      have hG := rowCount_diff hg (transpose x)
      have h1 := hx.2.1
      have h2 := hx.2.2
      unfold R C at h2
      unfold countBoth at *
      omega
    rw [row_complement point k _ (rank_event_pos point hkm (by omega))] at hle
    have hc : ((R.card:ℝ) + C.card) + ((F.card:ℝ) + G.card) = number m n k := by
      rw [number,add_add_add_comm]
      exact_mod_cast congrArg₂ Nat.add (card_sdiff_add_card_eq_card hf)
        (card_sdiff_add_card_eq_card hg)
    have hN : 0 < number m n k :=
      zero_lt_one.trans_le ((family_pos hkm).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    have he : ((R.card:ℝ) + C.card) / number m n k +
        ((F.card:ℝ) + G.card) / number m n k = 1 := by
      rw [← add_div,hc, div_self hN.ne']
    linarith only [hC,hle,he]

def colTop (m n k : ℕ) (p : ℝ) : Finset (Core.Space n) :=
  if m = n then lazyTop n k p else ∅

def noTop (k : ℕ) (p : ℝ) (x : Sample m n) : Prop :=
  ¬ 0 < countBoth (lazyTop m k p) (colTop m n k p) x

theorem colTop_subset (m n k : ℕ) (p : ℝ) : colTop m n k p ⊆ colList m n k := by
  unfold colTop colList
  split
  · exact lazyTop_subset ..
  · exact Subset.refl _

theorem top_fraction (m n k : ℕ) (p : ℝ) :
    (((lazyTop m k p).card:ℝ) + (colTop m n k p).card) / number m n k =
      ((lazyTop m k p).card:ℝ) / (Partition.family m k).card := by
  by_cases h : m = n
  · subst m
    rw [number_eq, multiplicity, colTop, ite_eq_left rfl, ite_eq_left rfl, ← two_mul,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  · simp [colTop, number, colList, h]

/-- The lazy parameter selects a family of subspaces. It does not change
the law of the matrix, which is always uniform on the sign cube. -/
theorem noTop_estimate (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n →
      (through = true ∨ 2 ≤ k ∨ m < n) → ∀ (point : Bool) (p : ℝ),
      |givenRowRank (m := m) (n := n) point k (noTop k p) -
        (1 - ((lazyTop m k p).card : ℝ)/(Partition.family m k).card)| ≤ r^n := by
  obtain ⟨r,hr,hr',h⟩ := uniform_unique through hgap k hk
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [h] with n hn m hkm hmn hc point p
  obtain ⟨hd,hu⟩ := hn m hkm hmn hc point
  have hi := selected_error point _ hkm hmn hu (lazyTop_subset m k p) (colTop_subset m n k p)
  rw [top_fraction] at hi
  unfold noTop
  rw [row_complement _ _ _ hd, sub_sub_sub_cancel_left, abs_sub_comm]
  exact hi

theorem noTop_uniform (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      (through = true ∨ 2 ≤ k ∨ m < n) → ∀ point : Bool, ∀ p : ℝ, 0 < p → p ≤ 1/32 →
      |(m : ℝ) * givenRowRank (m := m) (n := n) point k (noTop k p) -
        2 * k * ((k : ℝ)-1) / 3| < ε := by
  intro ε hε
  obtain ⟨r,hr,hr',hc⟩ := noTop_estimate through hgap k hk
  have hs := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hr'
  have he := hs.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((((eventually_gt_atTop k).and (lazyTop_ratio_uniform k (ε/2) (half_pos hε))).and hc).and he)
  refine ⟨M,?_⟩
  intro m n hm hmn hcut point p hp hp'
  obtain ⟨hkm,ht⟩ := (hM m hm).1.1
  obtain ⟨⟨_,hn⟩,her⟩ := hM n (hm.trans hmn)
  have hu := hn m hkm hmn hcut point p
  refine lt_of_le_of_lt (abs_sub_le _ ((m : ℝ) *
    (1 - ((lazyTop m k p).card : ℝ) / (Partition.family m k).card)) _) ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  rw [pow_one] at her
  have hb := (mul_le_mul (Nat.cast_le.mpr hmn) hu (abs_nonneg _) (Nat.cast_nonneg n)).trans_lt her
  exact (add_lt_add hb (ht p hp hp')).trans_eq (add_halves ε)

end FiniteMath.Boundary.Links
end
