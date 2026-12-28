module

public import Review.CliqueMoreProof.CliqueToggle
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# The blocks fill the places in order, and the word reaches every residue
-/
namespace CliqueMore
open Finset

variable {N s g m : ℕ}

lemma count_spec {h a : ℕ} (hc : count N s g m h a ≠ 0) :
    s*(h+1)+2 ≤ N ∧ g ≤ 2^wide N s h ∧ (count N s g m h a + 2) * 2^wide N s h ≤ m-a := by
  unfold count at hc ⊢
  split_ifs at hc ⊢ with h1
  swap
  · exact absurd rfl hc
  obtain ⟨h2, h3, h4⟩ := h1
  refine ⟨h2, h3, ?_⟩
  have p := Nat.two_pow_pos (wide N s h)
  have : 4 ≤ (m-a)/2^wide N s h := (Nat.le_div_iff_mul_le p).mpr h4.le
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.div_mul_le_self _ _

lemma count_mul (h a : ℕ) : count N s g m h a * 2^wide N s h ≤ m-a := by
  by_cases hc : count N s g m h a = 0
  · simp [hc]
  · have := (count_spec hc).2.2
    rw [add_mul] at this
    omega

lemma place_le (hg : g ≤ m) (h : ℕ) : place N s g m h ≤ m := by
  induction h with
  | zero => exact hg
  | succ h ih =>
    have := count_mul (N := N) (s := s) (g := g) (m := m) h (place N s g m h)
    simp only [place]; omega

lemma place_mono : Monotone (place N s g m) :=
  monotone_nat_of_le_succ fun h => by simp only [place]; omega

lemma low_le (h : ℕ) : g ≤ place N s g m h := place_mono (Nat.zero_le h)

lemma place_next (h : ℕ) : place N s g m (h+1) = place N s g m h + rows N s g m h * 2^wide N s h := rfl

lemma core_fits (hg : g ≤ m) {h : ℕ} (hc : rows N s g m h ≠ 0) :
    place N s g m h + (rows N s g m h+1)*2^wide N s h + g - 1 ≤ m := by
  obtain ⟨_, h2, h3⟩ := count_spec hc
  have := place_le (N := N) (s := s) hg h
  change (rows N s g m h + 2) * _ ≤ _ at h3
  rw [show rows N s g m h+2 = rows N s g m h+1+1 by ring, add_one_mul] at h3
  omega

lemma wide_lt (hn : N < 2^g) (h : ℕ) : wide N s h < 2^g := (Nat.sub_le _ _).trans_lt hn

/-- Each place below the end belongs to a low vertex or to a unique bit of a block. -/
lemma find {H p : ℕ} (hp : p < place N s g m H) :
    p < g ∨ ∃ h < H, ∃ i < rows N s g m h, ∃ r < 2^wide N s h, p = place N s g m h + i*2^wide N s h + r := by
  induction H with
  | zero => exact .inl hp
  | succ H ih =>
    by_cases hl : p < place N s g m H
    · rcases ih hl with h | ⟨h, hh, k⟩
      · exact .inl h
      · exact .inr ⟨h, by omega, k⟩
    · rw [place_next] at hp
      have q := Nat.two_pow_pos (wide N s H)
      refine .inr ⟨H, by omega, (p-place N s g m H)/2^wide N s H, ?_,
        (p-place N s g m H)%2^wide N s H, Nat.mod_lt _ q, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul q]; omega
      · rw [add_assoc, Nat.div_add_mod']; omega

/-! ## Words -/

theorem total_turn (hg : g ≤ m) (hn : N < 2^g) {p w w' : ℕ} (hp : p < place N s g m N)
    (off : w.testBit p = false) (bits : ∀ x, w'.testBit x = (w.testBit x || decide (x = p))) :
    total N s g m w' ≡ total N s g m w + 2^p [MOD 2^(p+1)] := by
  unfold total
  rcases find hp with hl | ⟨h, hh, i, hi, r, hr, e⟩
  · have h1 : (∑ j ∈ range g, 2^(j + if w'.testBit j then 1 else 0)) =
        (∑ j ∈ range g, 2^(j + if w.testBit j then 1 else 0)) + 2^p := by
      rw [← add_sum_erase _ _ (mem_range.mpr hl), ← add_sum_erase _ _ (mem_range.mpr hl), add_right_comm]
      congr 1
      · simp [bits, off, pow_succ, mul_two]
      · exact sum_congr rfl fun j hj => by simp [bits, (mem_erase.mp hj).1]
    have h2 : (∑ h ∈ range N, added w' g m (place N s g m h) (wide N s h) (rows N s g m h)) =
        ∑ h ∈ range N, added w g m (place N s g m h) (wide N s h) (rows N s g m h) := by
      refine sum_congr rfl fun h _ => added_congr fun x hx _ => ?_
      have := low_le (N := N) (s := s) (g := g) (m := m) h
      simp [bits, show x ≠ p by omega]
    rw [h1, h2, add_right_comm]
  · have hg' := low_le (N := N) (s := s) (g := g) (m := m) h
    have h1 : (∑ j ∈ range g, 2^(j + if w'.testBit j then 1 else 0)) =
        ∑ j ∈ range g, 2^(j + if w.testBit j then 1 else 0) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      simp [bits, show j ≠ p by omega]
    rw [h1, add_assoc]
    refine Nat.ModEq.add_left _ ?_
    have hm : h ∈ range N := mem_range.mpr hh
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, add_right_comm]
    have H : Turn w w' g m (place N s g m h) (wide N s h) (rows N s g m h) i r :=
      ⟨wide_lt hn h, hg', core_fits hg (by omega), hi, hr, e ▸ off, fun x => by rw [bits, e]⟩
    have ht := H.added_turn
    rw [← e] at ht
    refine (Nat.ModEq.add_right _ ht).trans ?_
    refine Nat.ModEq.add_left _ ?_
    refine congrArg (· % 2^(p+1)) ?_
    refine sum_congr rfl fun h' hh' => added_congr fun x hx hx' => ?_
    have hne := (mem_erase.mp hh').1
    rw [← place_next] at hx'
    have : x ≠ p := by
      rintro rfl
      have h3 : x < place N s g m (h+1) := by
        rw [place_next, e]
        have : (i+1)*2^wide N s h ≤ rows N s g m h * 2^wide N s h := Nat.mul_le_mul_right _ hi
        rw [add_one_mul] at this
        omega
      have h4 : place N s g m h ≤ x := by omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := place_mono (N := N) (s := s) (g := g) (m := m) (show h'+1 ≤ h by omega); omega
      · have := place_mono (N := N) (s := s) (g := g) (m := m) (show h+1 ≤ h' by omega); omega
    simp [bits, this]

lemma bits_add {w p : ℕ} (hw : w < 2^p) (x : ℕ) : (w+2^p).testBit x = (w.testBit x || decide (x = p)) := by
  rcases lt_trichotomy x p with h | rfl | h
  · rw [add_comm, Nat.testBit_two_pow_add_gt h]; simp [h.ne]
  · rw [add_comm, Nat.testBit_two_pow_add_eq]; simp [Nat.testBit_lt_two_pow hw]
  · have h1 : w+2^p < 2^x := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p+1 ≤ x from h)
      rw [pow_succ] at this; omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow (by omega)]; simp [h.ne']

lemma mod_next (x p : ℕ) : x % 2^(p+1) = x % 2^p + 2^p * (if x.testBit p then 1 else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
  have := Nat.mod_two_eq_zero_or_one (x/2^p)
  rcases this with h | h <;> simp [h]

theorem word_spec (hg : g ≤ m) (hn : N < 2^g) (y : ℕ) {p : ℕ} (hp : p ≤ place N s g m N) :
    word N s g m y p < 2^p ∧ total N s g m (word N s g m y p) ≡ y [MOD 2^p] := by
  induction p with
  | zero => simp [word, Nat.ModEq, Nat.mod_one]
  | succ p ih =>
    obtain ⟨hw, hm⟩ := ih (by omega)
    simp only [word]
    split_ifs with hb
    · refine ⟨hw.trans (Nat.pow_lt_pow_right (by decide) (by omega)), ?_⟩
      unfold Nat.ModEq at *
      rw [mod_next, mod_next, hm, hb]
    · refine ⟨by rw [pow_succ]; omega, ?_⟩
      refine (total_turn hg hn (p := p) (by omega) (Nat.testBit_lt_two_pow hw) (bits_add hw)).trans ?_
      have q := Nat.two_pow_pos p
      unfold Nat.ModEq at *
      rw [Nat.add_mod, mod_next (total _ _ _ _ _), hm, mod_next y,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self p))]
      have hy := Nat.mod_lt y q
      cases h1 : (total N s g m (word N s g m y p)).testBit p <;> cases h2 : y.testBit p <;>
        simp_all
      · rw [Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
      · rw [add_assoc, ← mul_two, ← pow_succ, Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]

/-! ## Costs -/

private lemma invariant (hs : 0 < s) (hp : 0 < g ∨ m = 0) (hg : g ≤ m) (hm : m ≤ 2^N) (h : ℕ) :
    m - place N s g m h ≤ 4*2^s*g ∨ (s*h ≤ N ∧ m - place N s g m h ≤ 2^(N-s*h)) := by
  induction h with
  | zero => right; simpa using (Nat.sub_le _ _).trans hm
  | succ h ih =>
    have mono := place_mono (N := N) (s := s) (g := g) (m := m) (show h ≤ h+1 by omega)
    by_cases hr : m - place N s g m h ≤ 4*2^s*g
    · left; omega
    obtain ⟨h1, h2⟩ := ih.resolve_left hr
    have hg0 : 0 < g := hp.resolve_right (by omega)
    have h3 : s+2 ≤ N-s*h := by
      by_contra! hc
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show N-s*h ≤ s+2 by omega)
      rw [pow_add] at h
      have := Nat.le_mul_of_pos_right (4*2^s) hg0
      omega
    have e : N-s*h = wide N s h + (s+2) := by unfold wide; rw [mul_add]; omega
    have h4 : 2^(N-s*h) = 4*2^s*2^wide N s h := by rw [e, pow_add, pow_add]; ring
    have h5 : 2^(N-s*(h+1)) = 4*2^wide N s h := by
      rw [show N-s*(h+1) = wide N s h + 2 by unfold wide; rw [mul_add] at *; omega, pow_add]; ring
    have h6 : g ≤ 2^wide N s h := by
      by_contra! hc
      rw [h4] at h2
      exact hr (h2.trans (Nat.mul_le_mul_left _ hc.le))
    right
    refine ⟨by rw [mul_add]; omega, ?_⟩
    rw [h5, place_next]
    by_cases h7 : 4*2^wide N s h < m - place N s g m h
    · have ht : rows N s g m h = (m-place N s g m h)/2^wide N s h - 2 :=
        if_pos ⟨by rw [mul_add]; omega, h6, h7⟩
      have q := Nat.two_pow_pos (wide N s h)
      have := (Nat.le_div_iff_mul_le q).mpr h7.le
      have h8 := Nat.div_add_mod' (m-place N s g m h) (2^wide N s h)
      have h9 := Nat.mod_lt (m-place N s g m h) q
      rw [ht, Nat.sub_mul]
      omega
    · omega

theorem left_over (hs : 0 < s) (hp : 0 < g ∨ m = 0) (hg : g ≤ m) (hm : m ≤ 2^N) :
    m - place N s g m N ≤ 4*2^s*g := by
  rcases invariant hs hp hg hm N with h | ⟨h1, h2⟩
  · exact h
  rcases hp with h | rfl
  · have h3 : N-s*N = 0 := by have := Nat.le_mul_of_pos_left N hs; omega
    rw [h3, pow_zero] at h2
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.two_pow_pos s)) h
    omega
  · simp

lemma weight_le (hs : 0 < s) (hp : 0 < g ∨ m = 0) (hg : g ≤ m) (hm : m ≤ 2^N) (h : ℕ) :
    weight N s g m h ≤ if s*(h+1)+2 ≤ N then N-s*h+(2*g+4*2^s) else 0 := by
  unfold weight
  split_ifs with h1 h2 h2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · obtain ⟨_, h4, h5⟩ := count_spec h1
    have q := Nat.two_pow_pos (wide N s h)
    have h6 : m - place N s g m h ≤ 4*2^s*2^wide N s h := by
      rcases invariant hs hp hg hm h with h8 | ⟨_, h8⟩
      · exact h8.trans (Nat.mul_le_mul_left _ h4)
      · refine h8.trans_eq ?_
        rw [show N-s*h = wide N s h + (s+2) by unfold wide; rw [mul_add] at *; omega, pow_add, pow_add]
        ring
    have h7 : rows N s g m h + 2 ≤ 4*2^s := Nat.le_of_mul_le_mul_right (h5.trans h6) q
    have : wide N s h ≤ N-s*h := by unfold wide; rw [mul_add]; omega
    omega
  · exact absurd (count_spec h1).1 h2

theorem before_le (hs : 0 < s) (hp : 0 < g ∨ m = 0) (hg : g ≤ m) (hm : m ≤ 2^N) (h : ℕ) :
    before N s g m h ≤ N*(N+s+2*(2*g+4*2^s))/(2*s) := by
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  have main : ∀ h, 2*s*before N s g m h +
      (N-s*h)*(N-s*h+s+2*(2*g+4*2^s)) ≤ N*(N+s+2*(2*g+4*2^s)) := by
    intro h
    induction h with
    | zero => simp [before]
    | succ h ih =>
      refine le_trans ?_ ih
      rw [before, sum_range_succ, ← before]
      have hw := weight_le hs hp hg hm h
      split_ifs at hw with h1
      · obtain ⟨d, hd⟩ : ∃ d, N-s*h = d+s := ⟨N-s*h-s, by rw [mul_add] at h1; omega⟩
        rw [show N-s*(h+1) = d by rw [mul_add] at *; omega, hd]
        rw [hd] at hw
        nlinarith [Nat.mul_le_mul_left (2*s) hw]
      · have : N-s*(h+1) ≤ N-s*h := Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
        have := Nat.mul_le_mul this (show N-s*(h+1)+s+2*(2*g+4*2^s) ≤ N-s*h+s+2*(2*g+4*2^s) by omega)
        rw [show weight N s g m h = 0 by omega, add_zero]
        omega
  have := main h
  omega

lemma added_le {w a ℓ t E : ℕ} (hE : ℓ+2*g+t ≤ E) :
    added w g m a ℓ t ≤ (if t = 0 then 0 else ℓ+2*g+t) * 2^(m+E) := by
  unfold added
  split_ifs with ht
  · simp
  refine (Nat.sub_le _ _).trans ?_
  calc _ ≤ ∑ i ∈ range (t+1), ∑ T ∈ range (2^(ℓ+2*g)), 2^m := by
        refine sum_le_sum fun i _ => sum_le_sum fun T _ => Nat.pow_le_pow_right (by decide) ?_
        exact (card_filter_le _ _).trans (card_range m).le
    _ = (t+1)*(2^(ℓ+2*g)*2^m) := by simp
    _ ≤ 2^t*(2^(ℓ+2*g)*2^m) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := t))
    _ = 2^(m+(ℓ+2*g+t)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2^(m+E) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

theorem total_le (hs : 0 < s) (hp : 0 < g ∨ m = 0) (hg : g ≤ m) (hm : m ≤ 2^N) (w : ℕ) :
    total N s g m w ≤ (g + before N s g m N) * 2^(m+(N+(2*g+4*2^s))) := by
  unfold total
  rw [add_mul, before, sum_mul]
  refine Nat.add_le_add ?_ (sum_le_sum fun h _ => ?_)
  · calc _ ≤ ∑ j ∈ range g, 2^(m+(N+(2*g+4*2^s))) := by
          refine sum_le_sum fun j hj => Nat.pow_le_pow_right (by decide) ?_
          have := mem_range.mp hj
          split_ifs <;> omega
      _ = _ := by simp
  · by_cases h0 : rows N s g m h = 0
    · simp [added, h0]
    · have hw := weight_le hs hp hg hm h
      have h1 : weight N s g m h = wide N s h + 2*g + rows N s g m h := if_neg h0
      refine (added_le (E := N+(2*g+4*2^s)) ?_).trans_eq rfl
      rw [← h1]
      refine hw.trans ?_
      split_ifs <;> omega

end CliqueMore
