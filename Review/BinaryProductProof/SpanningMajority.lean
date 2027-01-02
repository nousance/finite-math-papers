module

public import Review.BinaryProductProof.SpanningWalkFive
public import Review.BinaryProductProof.SpanningWalkSix

@[expose] public section

/-! # The majority event -/

noncomputable section
namespace SignProjection.Spanning.Tables

open scoped Classical

/-- The probability that the smaller number of types is `r+1`. -/
def share (r m g : ℕ) : ℚ :=
  ((observedKinds r m (m+g) fun k => k = r+1).ncard : ℚ) / (observedKinds r m (m+g) fun _ => True).ncard

theorem kinds_finite (r m n : ℕ) (p : ℕ → Prop) : (observedKinds r m n p).Finite :=
  (signs_finite m n).subset fun _ h => h.1

theorem kinds_split (r m n : ℕ) (p : ℕ → Prop) : (observedKinds r m n fun _ => True).ncard =
    (observedKinds r m n p).ncard + (observedKinds r m n fun k => ¬ p k).ncard := by
  rw [← Set.ncard_union_eq _ (kinds_finite r m n _) (kinds_finite r m n _)]
  · congr 1
    ext X
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩
      by_cases h : p (min (types X) (types (turned X)))
      · exact Or.inl ⟨h1, h2, h3, h4, h⟩
      · exact Or.inr ⟨h1, h2, h3, h4, h⟩
    · rintro (⟨h1, h2, h3, h4, -⟩ | ⟨h1, h2, h3, h4, -⟩) <;> exact ⟨h1, h2, h3, h4, trivial⟩
  · exact Set.disjoint_left.mpr fun X h h' => h'.2.2.2.2 h.2.2.2.2

section
variable {r L K lo β : ℕ} {T : List (ℕ × ℕ × ℕ)} {A : List (List ℤ)}

theorem share_sign (hr : 1 ≤ r) (hL : 0 < L) (hC : ∀ i j, basics (r-1) i j = entry T i j)
    (hv : valid r L K T = true) (hA : expand r L T = A) {m : ℕ} (hm : 1 ≤ m) (g : ℕ) :
    (1/2 < share r m g ↔ 0 < D A m g) ∧ (D A m g ≠ 0 → share r m g ≠ 1/2) ∧
      (D A m g < 0 → share r m g < 1/2) := by
  have h := margin hr hC hv hA hm (show 1 ≤ m+g by omega)
  change _ = _ * D A m g at h
  have split := kinds_split r m (m+g) fun k => k = r+1
  rw [share]
  change (_ : ℤ) * (((observedKinds r m (m+g) fun k => k = r+1).ncard : ℤ) -
    (observedKinds r m (m+g) fun k => ¬ k = r+1).ncard) = _ at h
  generalize (observedKinds r m (m+g) fun _ => True).ncard = t at split ⊢
  generalize (observedKinds r m (m+g) fun k => k = r+1).ncard = u at h split ⊢
  generalize (observedKinds r m (m+g) fun k => ¬ k = r+1).ncard = v at h split
  subst split
  have hL' : (0 : ℤ) < L := Int.natCast_pos.mpr hL
  have h2 : (0 : ℤ) < (2^(m+(m+g)-1) : ℕ) := Int.natCast_pos.mpr (Nat.pow_pos (by norm_num))
  have pos : 0 < D A m g ↔ v < u := by
    rw [← mul_pos_iff_of_pos_left h2, ← h, mul_pos_iff_of_pos_left hL', sub_pos, Nat.cast_lt]
  have neg : D A m g < 0 ↔ u < v := by
    rw [← neg_pos, ← mul_pos_iff_of_pos_left h2, mul_neg, ← h, ← mul_neg, mul_pos_iff_of_pos_left hL',
      neg_sub, sub_pos, Nat.cast_lt]
  have low : u < v → (u : ℚ) / (u+v : ℕ) < 1/2 := by
    intro lt
    have : (0 : ℚ) < (u+v : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ this]
    have : (u : ℚ) < v := Nat.cast_lt.mpr lt
    push_cast
    linarith
  have high : v < u → 1/2 < (u : ℚ) / (u+v : ℕ) := by
    intro lt
    have : (0 : ℚ) < (u+v : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [lt_div_iff₀ this]
    have : (v : ℚ) < u := Nat.cast_lt.mpr lt
    push_cast
    linarith
  refine ⟨⟨fun lt => pos.mpr ?_, fun p => high (pos.mp p)⟩, fun ne => ?_, fun p => low (neg.mp p)⟩
  · by_contra no
    rcases (not_lt.mp no).eq_or_lt with rfl | lt'
    · by_cases z : u = 0
      · subst z; norm_num at lt
      · have : (0 : ℚ) < (u+u : ℕ) := Nat.cast_pos.mpr (by omega)
        rw [lt_div_iff₀ this] at lt
        push_cast at lt
        linarith
    · exact absurd lt (not_lt.mpr (low lt').le)
  · rcases ne.lt_or_gt with p | p
    · exact (low (neg.mp p)).ne
    · exact (high (pos.mp p)).ne'

theorem stirling_pos {n k : ℕ} (hk : 1 ≤ k) (h : k ≤ n) : 0 < Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    rw [Nat.stirlingSecond_succ_succ]
    rcases Nat.lt_or_ge n (k+1) with lt | le
    · have e : k = n := by omega
      subst e
      rw [Nat.stirlingSecond_self]
      omega
    · exact Nat.add_pos_left (Nat.mul_pos (by omega) (ih (by omega) le)) _

theorem possible (hr : 1 ≤ r) (hC : ∀ i j, basics (r-1) i j = entry T i j) (hv : valid r L K T = true)
    (cell : 0 < entry T r r) {m : ℕ} (hm : r+1 ≤ m) (g : ℕ) :
    0 < (observedKinds r m (m+g) fun _ => True).ncard := by
  have big : ∀ i j, K ≤ i+1 ∨ K ≤ j+1 → basics (r-1) i j = 0 := fun i j h => by
    rw [hC, entry_large hv i j h]
  have rK : r+1 < K := by
    by_contra no
    rw [entry_large hv r r (by omega)] at cell
    exact cell.false
  rw [observed_eq hr (by omega) (by omega) _ big]
  refine Nat.mul_pos (Nat.pow_pos (by norm_num)) ?_
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨r+1, Finset.mem_range.mpr rK, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨r+1, Finset.mem_range.mpr rK, ?_⟩
  rw [ite_eq_left ⟨Nat.lt_succ_self r, Nat.lt_succ_self r, trivial⟩, Nat.add_sub_cancel, hC]
  exact Nat.mul_pos (Nat.mul_pos cell (stirling_pos (by omega) hm)) (stirling_pos (by omega) (by omega))

end

/-! ## Rank six -/

section
variable (h5 : ∀ i j, basics 5 i j = entry table5 i j)
include h5

theorem sign5 {m : ℕ} (hm : 7 ≤ m) (g : ℕ) :
    (1/2 < share 6 m g ↔ 0 < D matrix5 m g) ∧ (D matrix5 m g ≠ 0 → share 6 m g ≠ 1/2) ∧
      (D matrix5 m g < 0 → share 6 m g < 1/2) :=
  share_sign (r := 6) (L := 23040) (by norm_num) (by norm_num) h5 valid5 expand5 (show 1 ≤ m by omega) g

theorem possible5 {m : ℕ} (hm : 7 ≤ m) (g : ℕ) : 0 < (observedKinds 6 m (m+g) fun _ => True).ncard :=
  possible (r := 6) (by norm_num) h5 valid5 (by decide +kernel) hm g

theorem threshold5 {m : ℕ} (hm : 7 ≤ m) :
    ∃ G, (∀ g, 1/2 < share 6 m g ↔ G ≤ g) ∧ ∀ g, g+1 < G → share 6 m g < 1/2 := by
  obtain ⟨G, h1, h2⟩ := rising5.threshold hm
  exact ⟨G, fun g => (sign5 h5 hm g).1.trans (h1 g), fun g lt => (sign5 h5 hm g).2.2 (h2 g lt)⟩

theorem small_squares5 {m : ℕ} (hm : 7 ≤ m) :
    1/2 < share 6 m 0 ↔ m ≤ 10 ∨ (62 ≤ m ∧ m ≤ 93) := by
  rw [(sign5 h5 hm 0).1]
  by_cases h : m < 7+95
  · have s := ranged_sound squares5 hm h
    rw [ev_D, beq_iff_eq] at s
    rw [← decide_eq_true_eq (p := 0 < D matrix5 m 0), s, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.ble_eq, Nat.ble_eq]
  · have := check_sound square5 (not_lt.mp h) (le_refl 0)
    rw [value_along, zero_mul, zero_add, value_D] at this
    constructor <;> intro h' <;> omega

theorem exact5 {m : ℕ} (h1 : 7 ≤ m) (h2 : m < 407) (g : ℕ) :
    (1/2 < share 6 m g ↔ (lookup exceptions5 m).getD (rounded (crossing 85 84 10 3 24 17 m)) ≤ g) ∧
      share 6 m g ≠ 1/2 := by
  have w : ∃ G, before 85 84 10 3 24 17 m G = true ∧ (G = 0 ∨ ¬ before 85 84 10 3 24 17 m (G-1) = true) ∧
      0 < D matrix5 m ((lookup exceptions5 m).getD G) ∧
        ((lookup exceptions5 m).getD G = 0 ∨ D matrix5 m ((lookup exceptions5 m).getD G - 1) < 0) := by
    rcases (show 7 ≤ m ∧ m < 57 ∨
      57 ≤ m ∧ m < 107 ∨
      107 ≤ m ∧ m < 157 ∨
      157 ≤ m ∧ m < 207 ∨
      207 ≤ m ∧ m < 257 ∨
      257 ≤ m ∧ m < 307 ∨
      307 ≤ m ∧ m < 357 ∨
      357 ≤ m ∧ m < 407 by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact walk_sound walk5a h h'
    · exact walk_sound walk5b h h'
    · exact walk_sound walk5c h h'
    · exact walk_sound walk5d h h'
    · exact walk_sound walk5e h h'
    · exact walk_sound walk5f h h'
    · exact walk_sound walk5g h h'
    · exact walk_sound walk5h h h'
  obtain ⟨G, t, t', s, s'⟩ := w
  have lt := fun g => crossing_lt (a := 85) (b := 84) (p := 10) (q := 3) (c := 24) (d := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m g
  rw [rounded_eq ((lt G).mpr t) (t'.imp id fun n h => n ((lt _).mp h))]
  obtain ⟨p, n⟩ := rising5.exact h1 s s' g
  exact ⟨(sign5 h5 h1 g).1.trans p, (sign5 h5 h1 g).2.1 n⟩

end

/-! ## Rank seven -/

section
variable (h6 : ∀ i j, basics 6 i j = entry table6 i j)
include h6

theorem sign6 {m : ℕ} (hm : 8 ≤ m) (g : ℕ) :
    (1/2 < share 7 m g ↔ 0 < D matrix6 m g) ∧ (D matrix6 m g ≠ 0 → share 7 m g ≠ 1/2) ∧
      (D matrix6 m g < 0 → share 7 m g < 1/2) :=
  share_sign (r := 7) (L := 2903040) (by norm_num) (by norm_num) h6 valid6 expand6 (show 1 ≤ m by omega) g

theorem possible6 {m : ℕ} (hm : 8 ≤ m) (g : ℕ) : 0 < (observedKinds 7 m (m+g) fun _ => True).ncard :=
  possible (r := 7) (by norm_num) h6 valid6 (by decide +kernel) hm g

theorem threshold6 {m : ℕ} (hm : 8 ≤ m) :
    ∃ G, (∀ g, 1/2 < share 7 m g ↔ G ≤ g) ∧ ∀ g, g+1 < G → share 7 m g < 1/2 := by
  obtain ⟨G, h1, h2⟩ := rising6.threshold hm
  exact ⟨G, fun g => (sign6 h6 hm g).1.trans (h1 g), fun g lt => (sign6 h6 hm g).2.2 (h2 g lt)⟩

theorem small_squares6 {m : ℕ} (hm : 8 ≤ m) : 1/2 < share 7 m 0 ↔ m ≤ 10 := by
  rw [(sign6 h6 hm 0).1]
  by_cases h : m < 8+53
  · have s := ranged_sound squares6 hm h
    rw [ev_D, beq_iff_eq] at s
    rw [← decide_eq_true_eq (p := 0 < D matrix6 m 0), s, Nat.ble_eq]
  · have := check_sound square6 (not_lt.mp h) (le_refl 0)
    rw [value_along, zero_mul, zero_add, value_D] at this
    constructor <;> intro h' <;> omega

theorem second_gap6 {m : ℕ} (hm : 8 ≤ m) : 1/2 < share 7 m 2 ↔ m ≤ 10 ∨ (36 ≤ m ∧ m ≤ 72) := by
  rw [(sign6 h6 hm 2).1]
  by_cases h : m < 8+70
  · have s := ranged_sound seconds6 hm h
    rw [ev_D, beq_iff_eq] at s
    rw [← decide_eq_true_eq (p := 0 < D matrix6 m 2), s, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.ble_eq, Nat.ble_eq]
  · have := check_sound second6 (not_lt.mp h) (le_refl 0)
    rw [value_along, zero_mul, zero_add, value_D] at this
    constructor <;> intro h' <;> omega

theorem exact6 {m : ℕ} (h1 : 8 ≤ m) (h2 : m < 208) (g : ℕ) :
    (1/2 < share 7 m g ↔ (lookup exceptions6 m).getD (rounded (crossing 33 32 5 1 16 11 m)) ≤ g) ∧
      share 7 m g ≠ 1/2 := by
  have w : ∃ G, before 33 32 5 1 16 11 m G = true ∧ (G = 0 ∨ ¬ before 33 32 5 1 16 11 m (G-1) = true) ∧
      0 < D matrix6 m ((lookup exceptions6 m).getD G) ∧
        ((lookup exceptions6 m).getD G = 0 ∨ D matrix6 m ((lookup exceptions6 m).getD G - 1) < 0) := by
    rcases (show 8 ≤ m ∧ m < 58 ∨
      58 ≤ m ∧ m < 108 ∨
      108 ≤ m ∧ m < 158 ∨
      158 ≤ m ∧ m < 208 by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact walk_sound walk6a h h'
    · exact walk_sound walk6b h h'
    · exact walk_sound walk6c h h'
    · exact walk_sound walk6d h h'
  obtain ⟨G, t, t', s, s'⟩ := w
  have lt := fun g => crossing_lt (a := 33) (b := 32) (p := 5) (q := 1) (c := 16) (d := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m g
  rw [rounded_eq ((lt G).mpr t) (t'.imp id fun n h => n ((lt _).mp h))]
  obtain ⟨p, n⟩ := rising6.exact h1 s s' g
  exact ⟨(sign6 h6 h1 g).1.trans p, (sign6 h6 h1 g).2.1 n⟩

end

end SignProjection.Spanning.Tables
