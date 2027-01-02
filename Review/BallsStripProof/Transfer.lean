module

public import Review.BallsStripProof.Switch

@[expose] public section

/-! # Moving one unit between two row sums -/

noncomputable section
namespace BallsStrip
open Finset
open scoped Classical

variable {R K : Type} [Fintype R] [Fintype K]

def flip (i j : R) (u : K) (X : R → K → Bool) : R → K → Bool :=
  fun a b => if b = u then X (Equiv.swap i j a) b else X a b

lemma flip_flip (i j : R) (u : K) (X : R → K → Bool) : flip i j u (flip i j u X) = X := by
  funext a b
  unfold flip
  split_ifs <;> simp

lemma flip_mem {r r' : R → ℕ} {c : K → ℕ} {X : R → K → Bool} (hX : X ∈ tab r c) {i j : R} {u : K}
    (hij : i ≠ j) (h1 : X i u = true) (h2 : X j u = false) (e1 : r i = r' i + 1)
    (e2 : r' j = r j + 1) (e3 : ∀ a, a ≠ i → a ≠ j → r' a = r a) : flip i j u X ∈ tab r' c := by
  rw [mem_tab] at hX ⊢
  obtain ⟨a1, a2⟩ := hX
  constructor
  · intro a
    have s0 : ∀ Y : R → K → Bool, ∑ b, (Y a b).toNat = (Y a u).toNat + ∑ b ∈ univ.erase u, (Y a b).toNat :=
      fun Y => (add_sum_erase _ _ (mem_univ u)).symm
    have s1 : ∑ b ∈ univ.erase u, (flip i j u X a b).toNat = ∑ b ∈ univ.erase u, (X a b).toNat := by
      refine sum_congr rfl fun b hb => ?_
      unfold flip
      rw [if_neg (ne_of_mem_erase hb)]
    have h := a1 a
    rw [s0] at h ⊢
    rw [s1]
    unfold flip
    simp only [if_true]
    by_cases hai : a = i
    · subst hai; simp [h1, h2] at h ⊢; omega
    · by_cases haj : a = j
      · subst haj; simp [h1, h2] at h ⊢; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj, e3 a hai haj]; exact h
  · intro b
    rw [← a2 b]
    unfold flip
    by_cases hb : b = u
    · simp only [hb, if_true]
      exact Equiv.sum_comp (Equiv.swap i j) fun a => (X a u).toNat
    · simp only [hb, if_false]

lemma flip_disc (X : R → K → Bool) (i j : R) (u : K) : disc (flip i j u X) i j = disc X i j := by
  unfold disc flip
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b = u
  · simp only [hb, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right, ne_comm]
  · simp only [hb, if_false]

/-- Tables with a marked place that can be switched. -/
lemma transfer_sum {r r' : R → ℕ} (c : K → ℕ) {i j : R}
    (hij : i ≠ j) (e1 : r i = r' i + 1)
    (e2 : r' j = r j + 1) (e3 : ∀ a, a ≠ i → a ≠ j → r' a = r a) (f : ℕ → ℝ) :
    ∑ X ∈ tab r c, (∑ u, if X i u = true ∧ X j u = false then (1 : ℝ) else 0) * f (disc X i j) =
      ∑ X ∈ tab r' c, (∑ u, if X i u = false ∧ X j u = true then (1 : ℝ) else 0) * f (disc X i j) := by
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm, sum_comm (s := tab r' c)]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (flip i j u) (flip i j u) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hX, h1, h2⟩ := mem_filter.1 hX
    refine mem_filter.2 ⟨flip_mem hX hij h1 h2 e1 e2 e3, ?_, ?_⟩ <;> simp [flip, h1, h2]
  · intro X hX
    obtain ⟨hX, h1, h2⟩ := mem_filter.1 hX
    have : flip i j u X = flip j i u X := by unfold flip; rw [Equiv.swap_comm]
    refine mem_filter.2 ⟨?_, ?_, ?_⟩
    · rw [this]
      exact flip_mem hX hij.symm h2 h1 e2 e1 fun a h3 h4 => (e3 a h4 h3).symm
    · simp [flip, h1, h2]
    · simp [flip, h1, h2]
  · intro X _; exact flip_flip i j u X
  · intro X _; exact flip_flip i j u X
  · intro X _; rw [flip_disc]

lemma places {r : R → ℕ} {c : K → ℕ} {X : R → K → Bool} (hX : X ∈ tab r c) (i j : R) :
    (∑ u, if X i u = true ∧ X j u = false then (1 : ℝ) else 0) = (disc X i j + r i - r j) / 2 ∧
    (∑ u, if X i u = false ∧ X j u = true then (1 : ℝ) else 0) = (disc X i j - r i + r j) / 2 := by
  obtain ⟨h1, -⟩ := mem_tab.1 hX
  have r1 : ∀ k, (r k : ℝ) = ∑ u, ((X k u).toNat : ℝ) := by
    intro k; rw [← h1 k]; push_cast; rfl
  have hdr : (disc X i j : ℝ) = ∑ u, if X i u ≠ X j u then (1 : ℝ) else 0 := by
    unfold disc; push_cast; rfl
  constructor
  · rw [r1, r1, hdr, ← sum_add_distrib, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    cases X i u <;> cases X j u <;> norm_num
  · rw [r1, r1, hdr, ← sum_sub_distrib, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    cases X i u <;> cases X j u <;> norm_num

/-- The lower estimate for one transfer. -/
theorem transfer {r r' : R → ℕ} (c : K → ℕ) {i j : R}
    (hij : i ≠ j) (e1 : r i = r' i + 1)
    (e2 : r' j = r j + 1) (e3 : ∀ a, a ≠ i → a ≠ j → r' a = r a)
    {g n M : ℝ} (n0 : 0 < n) (g0 : 0 < g) (g1 : g ≤ 1) (hR : (Fintype.card R : ℝ) ≤ n)
    (hr : g * n ≤ r i) (hc : ∀ u, g * n ≤ Fintype.card R - c u) (hM : ∀ k, |(r i : ℝ) - r k| ≤ M)
    (hM1 : M ≤ g ^ 2 * n / 32) (hn : 64 ≤ g ^ 2 * n) :
    (1 - 192 * (M + 1) / (g ^ 2 * n)) * (#(tab r c) : ℝ) ≤ #(tab r' c) := by
  set G := g ^ 2 * n with hG
  have G0 : 0 < G := by positivity
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM i)
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, G / 16 - 1 ≤ t ∧ (t : ℝ) ≤ G / 16 :=
    ⟨⌊G / 16⌋₊, by linarith [Nat.lt_floor_add_one (G / 16)], Nat.floor_le (by positivity)⟩
  have hfew := few r c hij n0 g0 g1 hR hr hc (fun k => (le_abs_self _).trans (hM k)) M0 t t
    (by rw [← hG]; linarith)
  have hN : (0 : ℝ) ≤ #(tab r c) := Nat.cast_nonneg _
  have hlow : (#(lows r c i j t) : ℝ) ≤ 32 / G * #(tab r c) := by
    have h2 : G / 32 ≤ (2 : ℝ) ^ t := by
      have : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
      have : G / 32 ≤ t := by linarith
      linarith
    have : G / 32 * #(lows r c i j t) ≤ #(tab r c) :=
      (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans hfew
    calc (#(lows r c i j t) : ℝ) = 32 / G * (G / 32 * #(lows r c i j t)) := by field_simp
      _ ≤ _ := by gcongr
  set D : ℝ := (r i : ℝ) - r j with hD
  have hD1 : |D| ≤ M := hM j
  obtain ⟨D1, D2⟩ := abs_le.1 hD1
  set f : ℕ → ℝ := fun w => if t < w then 2 / (w - D + 2) else 0 with hf
  have hden : ∀ w : ℕ, t < w → G / 64 ≤ (w : ℝ) - D + 2 := by
    intro w hw
    have : (t : ℝ) + 1 ≤ w := by exact_mod_cast hw
    linarith
  have key := transfer_sum c hij e1 e2 e3 f
  have upper : ∑ X ∈ tab r' c, (∑ u, if X i u = false ∧ X j u = true then (1 : ℝ) else 0) *
      f (disc X i j) ≤ #(tab r' c) := by
    rw [← nsmul_one, ← sum_const]
    refine sum_le_sum fun X hX => ?_
    rw [(places hX i j).2]
    have e1' : (r i : ℝ) = r' i + 1 := by exact_mod_cast e1
    have e2' : (r' j : ℝ) = r j + 1 := by exact_mod_cast e2
    simp only [hf]
    split_ifs with hw
    · have h := hden _ hw
      have h' : (0 : ℝ) < (disc X i j : ℝ) - D + 2 := by linarith
      have : ((disc X i j : ℝ) - r' i + r' j) / 2 * (2 / ((disc X i j : ℝ) - D + 2)) = 1 := by
        have e : (disc X i j : ℝ) - r' i + r' j = (disc X i j : ℝ) - D + 2 := by rw [hD]; linarith
        rw [e]; field_simp
      exact this.le
    · simp
  have lower : (1 - 128 * (M + 1) / G) * (#(tab r c) - #(lows r c i j t)) ≤
      ∑ X ∈ tab r c, (∑ u, if X i u = true ∧ X j u = false then (1 : ℝ) else 0) * f (disc X i j) := by
    have e : (#(tab r c) : ℝ) - #(lows r c i j t) = #{X ∈ tab r c | ¬ disc X i j ≤ t} := by
      have := card_filter_add_card_filter_not (s := tab r c) (fun X => disc X i j ≤ t)
      unfold lows
      rw [← this]; push_cast; ring
    rw [e, mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun X hX => ?_
    rw [(places hX i j).1]
    simp only [hf]
    by_cases hw : disc X i j ≤ t
    · simp [hw, not_lt.2 hw]
    · have hw' : t < disc X i j := not_le.1 hw
      rw [if_pos hw, if_pos hw']
      have h := hden _ hw'
      have h' : (0 : ℝ) < (disc X i j : ℝ) - D + 2 := by linarith
      have : ((disc X i j : ℝ) + r i - r j) / 2 * (2 / ((disc X i j : ℝ) - D + 2)) =
          1 - (2 - 2 * D) / ((disc X i j : ℝ) - D + 2) := by
        field_simp; rw [hD]; ring
      rw [this]
      have : (2 - 2 * D) / ((disc X i j : ℝ) - D + 2) ≤ 128 * (M + 1) / G := by
        rw [div_le_div_iff₀ h' G0]
        nlinarith
      linarith
  have h1 := lower.trans (key.le.trans upper)
  refine le_trans ?_ h1
  have a0 : 0 ≤ 128 * (M + 1) / G := by positivity
  have h2 : (0 : ℝ) ≤ #(lows r c i j t) := Nat.cast_nonneg _
  have h3 : 32 / G ≤ 64 * (M + 1) / G := by gcongr; linarith
  have h4 : 192 * (M + 1) / G = 128 * (M + 1) / G + 64 * (M + 1) / G := by ring
  rw [h4]
  nlinarith [mul_nonneg a0 h2, mul_le_mul_of_nonneg_right h3 hN]

/-- Any two lists of row sums with the same total. -/
theorem transfers (c : K → ℕ) (lo hi : ℕ) {g n M : ℝ} (n0 : 0 < n) (g0 : 0 < g) (g1 : g ≤ 1)
    (hR : (Fintype.card R : ℝ) ≤ n)
    (hr : g * n ≤ lo) (hc : ∀ u, g * n ≤ Fintype.card R - c u) (hM : (hi : ℝ) - lo ≤ M) (M0 : 0 ≤ M)
    (hM1 : M ≤ g ^ 2 * n / 32) (hn : 64 ≤ g ^ 2 * n) (hq : 192 * (M + 1) / (g ^ 2 * n) ≤ 1)
    (N : ℕ) : ∀ (r r' : R → ℕ),
    (∀ i, lo ≤ r i ∧ r i ≤ hi) → (∀ i, lo ≤ r' i ∧ r' i ≤ hi) → ∑ i, r i = ∑ i, r' i →
    ∑ i, ((r i - r' i) + (r' i - r i)) ≤ N →
    (1 - 192 * (M + 1) / (g ^ 2 * n)) ^ N * (#(tab r c) : ℝ) ≤ #(tab r' c) := by
  have q0 : 0 ≤ 1 - 192 * (M + 1) / (g ^ 2 * n) := by linarith
  induction N with
  | zero =>
    intro r r' _ _ _ h
    have : r = r' := by
      funext i
      have := (sum_eq_zero_iff.1 (Nat.le_zero.1 h)) i (mem_univ i)
      omega
    rw [this]; simp
  | succ N ih =>
    intro r r' h1 h2 h3 h4
    by_cases hrr : r = r'
    · subst hrr
      have q1 : 1 - 192 * (M + 1) / (g ^ 2 * n) ≤ 1 := by
        have : 0 ≤ 192 * (M + 1) / (g ^ 2 * n) := by positivity
        linarith
      calc _ ≤ 1 * (#(tab r c) : ℝ) := by gcongr; exact pow_le_one₀ q0 q1
        _ = _ := one_mul _
    · obtain ⟨i, hi1⟩ : ∃ i, r' i < r i := by
        by_contra hcon
        push Not at hcon
        exact hrr (funext fun i => (sum_eq_sum_iff_of_le fun i _ => hcon i).1 h3 i (mem_univ i))
      obtain ⟨j, hj1⟩ : ∃ i, r i < r' i := by
        by_contra hcon
        push Not at hcon
        exact hrr (funext fun i => ((sum_eq_sum_iff_of_le fun i _ => hcon i).1 h3.symm i (mem_univ i)).symm)
      have hij : i ≠ j := by rintro rfl; omega
      set q : R → ℕ := fun a => if a = i then r i - 1 else if a = j then r j + 1 else r a with hqd
      have qi : q i = r i - 1 := by simp [hqd]
      have qj : q j = r j + 1 := by simp [hqd, hij.symm]
      have qa : ∀ a, a ≠ i → a ≠ j → q a = r a := fun a h h' => by simp [hqd, h, h']
      have split : ∀ F : R → ℕ, ∑ a, F a = F i + (F j + ∑ a ∈ (univ.erase i).erase j, F a) := by
        intro F
        rw [add_sum_erase (univ.erase i) F (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
          add_sum_erase _ _ (mem_univ i)]
      have rest : ∀ a ∈ (univ.erase i).erase j, q a = r a := fun a ha =>
        qa a (ne_of_mem_erase (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      have hsum : ∑ a, q a = ∑ a, r a := by
        obtain ⟨S, hS1, hS2⟩ : ∃ S, ∑ a, q a = q i + (q j + S) ∧ ∑ a, r a = r i + (r j + S) :=
          ⟨_, by rw [split q, sum_congr rfl rest], split r⟩
        rw [hS1, hS2, qi, qj]; omega
      have hdist : ∑ a, ((q a - r' a) + (r' a - q a)) ≤ N := by
        rw [split] at h4 ⊢
        rw [sum_congr rfl fun a ha => by rw [rest a ha], qi, qj]; omega
      have hq2 : ∀ a, lo ≤ q a ∧ q a ≤ hi := by
        intro a
        by_cases ha : a = i
        · subst ha; have := h1 a; have := h2 a; omega
        · by_cases ha' : a = j
          · subst ha'; have := h1 a; have := h2 a; omega
          · rw [qa a ha ha']; exact h1 a
      have step := ih q r' hq2 h2 (hsum.trans h3) hdist
      have one := transfer (r := r) (r' := q) c hij (by omega) (by omega) qa n0 g0 g1 hR
        (hr.trans (by exact_mod_cast (h1 i).1)) hc (M := M) (by
          intro k
          have a1 : (lo : ℝ) ≤ r i := by exact_mod_cast (h1 i).1
          have a2 : (r i : ℝ) ≤ hi := by exact_mod_cast (h1 i).2
          have a3 : (lo : ℝ) ≤ r k := by exact_mod_cast (h1 k).1
          have a4 : (r k : ℝ) ≤ hi := by exact_mod_cast (h1 k).2
          rw [abs_le]; constructor <;> linarith) hM1 hn
      calc _ = (1 - 192 * (M + 1) / (g ^ 2 * n)) ^ N *
            ((1 - 192 * (M + 1) / (g ^ 2 * n)) * (#(tab r c) : ℝ)) := by ring
        _ ≤ (1 - 192 * (M + 1) / (g ^ 2 * n)) ^ N * #(tab q c) := by gcongr
        _ ≤ _ := step

end BallsStrip
