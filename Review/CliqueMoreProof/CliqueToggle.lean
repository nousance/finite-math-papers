module

public import Review.CliqueMoreProof.CliqueLink
public import Mathlib.Data.Nat.BinaryRec

@[expose] public section
/-!
# One changed bit changes the number of cliques at its own place first
-/
namespace CliqueMore
open Finset

variable {w w' g m a ℓ t i r : ℕ}

/-- The sum in the definition of `added`: all cliques of the core with one block. -/
def whole (w g m a ℓ t : ℕ) : ℕ :=
  ∑ i ∈ range (t+1), ∑ T ∈ range (2^(ℓ+2*g)), 2^seen w g m a ℓ t i T

lemma added_eq (ht : 0 < t) : added w g m a ℓ t = whole w g m a ℓ t - 2^m := by
  simp [added, whole, ht.ne']

lemma whole_ge : 2^m ≤ whole w g m a ℓ t := by
  have h : 2^seen w g m a ℓ t t 0 ≤ whole w g m a ℓ t := by
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ T ∈ range (2^(ℓ+2*g)), 2^seen w g m a ℓ t i T)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t)))
    exact single_le_sum (f := fun T => 2^seen w g m a ℓ t t T) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.two_pow_pos _))
  have : seen w g m a ℓ t t 0 = m := by simp [seen]
  rwa [this] at h

/-- Only the bits of the block matter. -/
lemma link_congr (d : ℕ) {x : ℕ} (hx : x < ℓ+2*g+t)
    (h : ∀ p, a ≤ p → p < a+t*2^ℓ → w.testBit p = w'.testBit p) :
    link w g a ℓ t d x = link w' g a ℓ t d x := by
  unfold link
  dsimp only
  split_ifs with h1 h2 h3 h4 <;> try rfl
  apply h _ (by omega)
  have : (x-(ℓ+2*g)+1)*2^ℓ ≤ t*2^ℓ := Nat.mul_le_mul_right _ (by omega)
  rw [add_one_mul] at this
  omega

lemma seen_congr {T : ℕ} (hi : i ≤ t) (h : ∀ p, a ≤ p → p < a+t*2^ℓ → w.testBit p = w'.testBit p) :
    seen w g m a ℓ t i T = seen w' g m a ℓ t i T := by
  rw [seen_eq, seen_eq]
  congr 1
  ext d
  rw [mem_filter, mem_filter]
  unfold Sees
  refine and_congr_right fun _ => and_congr ?_ ?_
  · by_cases e : i = t
    · simp [e]
    · rw [link_congr d (by omega) h]
  · refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [link_congr d (by omega) h]

lemma added_congr (h : ∀ p, a ≤ p → p < a+t*2^ℓ → w.testBit p = w'.testBit p) :
    added w g m a ℓ t = added w' g m a ℓ t := by
  unfold added
  congr 2
  refine sum_congr rfl fun i hi => sum_congr rfl fun T _ => ?_
  rw [seen_congr (by have := mem_range.mp hi; omega) h]

lemma exists_names (g ℓ r : ℕ) : ∃ T < 2^(ℓ+2*g), Names g ℓ r T := by
  refine ⟨Nat.ofBits (fun x : Fin (ℓ+2*g) => address ℓ r x), Nat.ofBits_lt_two_pow _, fun x hx => ?_⟩
  exact Nat.testBit_ofBits_lt _ _ hx

lemma eq_of_digits {L S T : ℕ} (hS : S < 2^L) (hT : T < 2^L) (h : ∀ x < L, S.testBit x = T.testBit x) :
    S = T := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < L
  · exact h x hx
  · rw [Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hT.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The hypotheses for one new bit at place a + i 2^ℓ + r. -/
structure Turn (w w' g m a ℓ t i r : ℕ) : Prop where
  room : ℓ < 2^g
  low : g ≤ a
  core : a+(t+1)*2^ℓ+g-1 ≤ m
  row : i < t
  column : r < 2^ℓ
  off : w.testBit (a+i*2^ℓ+r) = false
  bits : ∀ p, w'.testBit p = (w.testBit p || decide (p = a+i*2^ℓ+r))

namespace Turn
variable (H : Turn w w' g m a ℓ t i r)
include H

lemma row_eq {i' r' : ℕ} (hr : r' < 2^ℓ) (h : a+i'*2^ℓ+r' = a+i*2^ℓ+r) : i' = i ∧ r' = r := by
  have hr2 := H.column
  have h1 : (r'+i'*2^ℓ)%2^ℓ = (r+i*2^ℓ)%2^ℓ := by congr 1; omega
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr2] at h1
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos ℓ) (by omega), h1⟩

/-- The adjacency changes for one pair only. -/
lemma link_eq (d x : ℕ) : link w' g a ℓ t d x =
    (link w g a ℓ t d x || decide (d = a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+r) ∧ x = ℓ+2*g+i)) := by
  have p := Nat.two_pow_pos ℓ
  have hr := H.column
  rcases lt_or_ge d (a-g+(t-1)*2^ℓ) with h | h
  · rw [link_offset h, link_offset h]
    simp [show ¬ d = a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+r) by omega]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases lt_or_ge (u+1) (2^ℓ+2*g) with h1 | h1
  · rw [link_slot h1, link_slot h1]
    simp [show ¬ u = 2^ℓ-1+2*g+r by omega]
  obtain ⟨v, rfl⟩ : ∃ v, u = 2^ℓ-1+2*g+v := ⟨u-(2^ℓ-1+2*g), by omega⟩
  rcases lt_or_ge v (2^ℓ) with h2 | h2
  · rw [link_data h2, link_data h2]
    by_cases hx : x < ℓ+2*g
    · simp [hx, show ¬ x = ℓ+2*g+i by omega]
    · simp only [hx, if_false, H.bits]
      congr 1
      rw [decide_eq_decide]
      constructor
      · intro h
        obtain ⟨h3, h4⟩ := H.row_eq h2 h
        exact ⟨by rw [h4], by omega⟩
      · rintro ⟨h3, rfl⟩
        have : v = r := by omega
        rw [this, Nat.add_sub_cancel_left]
  · rw [link_far (by omega), link_far (by omega)]
    simp [show ¬ v = r by omega]

lemma data_lt : a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+r) < m := by
  have p := Nat.two_pow_pos ℓ
  have h1 := H.row
  have h2 := H.column
  have h3 := H.core
  have h4 := H.low
  have ht : (t+1)*2^ℓ = (t-1)*2^ℓ + 2^ℓ + 2^ℓ := by
    obtain ⟨t, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

lemma slots_lt {u : ℕ} (hu : u+1 < 2^ℓ+2*g) : a-g+(t-1)*2^ℓ+u < m := by
  have := H.data_lt; omega

/-- Selectors other than i, and sets outside the address, keep their core vertices. -/
lemma seen_same {i' T : ℕ} (h : i' ≠ i ∨ ∃ x < ℓ+2*g, T.testBit x ∧ address ℓ r x = false) :
    seen w' g m a ℓ t i' T = seen w g m a ℓ t i' T := by
  rw [seen_eq, seen_eq]
  congr 1
  ext d
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  have slots : (∀ x < ℓ+2*g, T.testBit x → link w' g a ℓ t d x) ↔
      ∀ x < ℓ+2*g, T.testBit x → link w g a ℓ t d x := by
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [H.link_eq]
    simp [show ¬ x = ℓ+2*g+i by omega]
  unfold Sees
  rw [slots]
  refine and_congr_left fun hs => ?_
  rw [H.link_eq]
  by_cases e : i' = i
  · obtain ⟨x, hx, ht, ha⟩ := h.resolve_left (by simp [e])
    have hd : ¬ d = a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+r) := by
      rintro rfl
      have := hs x hx ht
      rw [link_data H.column, if_pos hx, ha] at this
      exact absurd this (by simp)
    simp [hd]
  · simp [e]

/-- For subsets of the address one core vertex is new. -/
lemma seen_more {T : ℕ} (h : ∀ x < ℓ+2*g, T.testBit x → address ℓ r x) :
    seen w' g m a ℓ t i T = seen w g m a ℓ t i T + 1 := by
  have hi := H.row
  have hnew : ¬ Sees w g a ℓ t i T (a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+r)) := by
    rintro ⟨hs, _⟩
    rw [link_data H.column] at hs
    simp [H.off, hi.ne] at hs
  rw [seen_eq, seen_eq, ← card_insert_of_notMem (a := a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+r))
    (fun hd => hnew (mem_filter.mp hd).2)]
  congr 1
  ext d
  simp only [mem_insert, mem_filter, mem_range]
  by_cases hd : d = a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+r)
  · simp only [hd, true_or, iff_true]
    refine ⟨H.data_lt, .inr ?_, fun x hx ht => ?_⟩
    · rw [H.link_eq]; simp
    · rw [H.link_eq, link_data H.column, if_pos hx, h x hx ht]; rfl
  · simp only [hd, false_or, Sees, H.link_eq, false_and, decide_false, Bool.or_false]

lemma seen_strict {T : ℕ} (hT : T < 2^(ℓ+2*g)) (h : ∀ x < ℓ+2*g, T.testBit x → address ℓ r x)
    (hne : ¬ Names g ℓ r T) : a+i*2^ℓ+r < seen w g m a ℓ t i T := by
  obtain ⟨T0, _, h0⟩ := exists_names g ℓ r
  rw [← seen_address H.room H.low H.core H.row H.column h0 H.off, seen_eq, seen_eq]
  have : ∃ x < ℓ+2*g, address ℓ r x = true ∧ T.testBit x = false := by
    by_contra! hc
    refine hne fun x hx => ?_
    cases hb : address ℓ r x
    · by_contra hn
      exact absurd (h x hx (by simpa using hn)) (by simp [hb])
    · simpa using hc x hx hb
  obtain ⟨x, hx, ha, hb⟩ := this
  have hu : ∃ u, u+1 < 2^ℓ+2*g ∧ slot ℓ u = x := by
    rcases lt_or_ge x ℓ with hl | hl
    · have p := Nat.two_pow_pos x
      have hp : 2^x < 2^ℓ := Nat.pow_lt_pow_right (by decide) hl
      refine ⟨2^x-1, by omega, ?_⟩
      rw [slot, Nat.sub_add_cancel p, if_pos hp, Nat.size_pow, Nat.add_sub_cancel]
    · have p := Nat.two_pow_pos ℓ
      refine ⟨2^ℓ-1+(x-ℓ), by omega, ?_⟩
      rw [slot, if_neg (by omega)]
      omega
  obtain ⟨u, hu, hs⟩ := hu
  have hi := H.row
  refine card_lt_card ⟨fun d hd => ?_, fun hd => ?_⟩
  · obtain ⟨hm, h1, h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hm, h1, fun x hx ht => h2 x hx (by rw [h0 x hx]; exact h x hx ht)⟩
  · have : a-g+(t-1)*2^ℓ+u ∈ (range m).filter (Sees w g a ℓ t i T0) := by
      refine hd (mem_filter.mpr ⟨mem_range.mpr (H.slots_lt hu), .inr ?_, fun y hy ht => ?_⟩)
      · rw [link_slot hu]; simp
      · rw [link_slot hu, hs]
        have : y ≠ x := by rintro rfl; simp [hb] at ht
        simp [this]
    have := (mem_filter.mp this).2.2 x hx (by rw [h0 x hx]; exact ha)
    rw [link_slot hu, hs] at this
    simp at this
    omega

theorem whole_turn : whole w' g m a ℓ t ≡ whole w g m a ℓ t + 2^(a+i*2^ℓ+r) [MOD 2^(a+i*2^ℓ+r+1)] := by
  obtain ⟨T0, hT0, h0⟩ := exists_names g ℓ r
  have hi := H.row
  set p := a+i*2^ℓ+r with hp
  have one : (∑ i' ∈ range (t+1), ∑ T ∈ range (2^(ℓ+2*g)), if i' = i ∧ T = T0 then 2^p else 0) = 2^p := by
    rw [sum_eq_single i, sum_eq_single T0]
    · simp
    · intro T _ h; simp [h]
    · intro h; exact absurd (mem_range.mpr hT0) h
    · intro i' _ h; simp [h]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have modsum {s : Finset ℕ} {f f' : ℕ → ℕ} (h : ∀ x ∈ s, f x ≡ f' x [MOD 2^(p+1)]) :
      ∑ x ∈ s, f x ≡ ∑ x ∈ s, f' x [MOD 2^(p+1)] := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (h x (mem_insert_self _ _)).add (ih fun y hy => h y (mem_insert_of_mem hy))
  conv_rhs => rw [← one]
  unfold whole
  rw [← sum_add_distrib]
  refine modsum fun i' _ => ?_
  rw [← sum_add_distrib]
  refine modsum fun T hT => ?_
  have hT := mem_range.mp hT
  by_cases e : i' = i
  swap
  · rw [H.seen_same (.inl e)]; simp [e, Nat.ModEq.refl]
  subst e
  by_cases hs : ∀ x < ℓ+2*g, T.testBit x → address ℓ r x
  swap
  · push Not at hs
    obtain ⟨x, hx, h1, h2⟩ := hs
    have : T ≠ T0 := by
      rintro rfl
      rw [h0 x hx] at h1
      exact h2 h1
    rw [H.seen_same (.inr ⟨x, hx, h1, by simpa using h2⟩)]
    simp [this, Nat.ModEq.refl]
  rw [H.seen_more hs]
  by_cases hn : Names g ℓ r T
  · have : T = T0 := eq_of_digits hT hT0 fun x hx => (hn x hx).trans (h0 x hx).symm
    subst this
    rw [seen_address H.room H.low H.core H.row H.column hn H.off]
    simp [pow_succ, mul_two, Nat.ModEq.refl, hp]
  · have : T ≠ T0 := by rintro rfl; exact hn h0
    have hlt := H.seen_strict hT hs hn
    simp only [this, and_false, if_false, add_zero]
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))).symm

theorem added_turn : added w' g m a ℓ t ≡ added w g m a ℓ t + 2^(a+i*2^ℓ+r) [MOD 2^(a+i*2^ℓ+r+1)] := by
  have hi := H.row
  have h := H.whole_turn
  rw [added_eq (by omega), added_eq (by omega)]
  have h1 := whole_ge (w := w) (g := g) (m := m) (a := a) (ℓ := ℓ) (t := t)
  have h2 := whole_ge (w := w') (g := g) (m := m) (a := a) (ℓ := ℓ) (t := t)
  apply Nat.ModEq.add_right_cancel' (2^m)
  rw [Nat.sub_add_cancel h2, add_right_comm (_ - _), Nat.sub_add_cancel h1]
  exact h

end Turn
end CliqueMore
