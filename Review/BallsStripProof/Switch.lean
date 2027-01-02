module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Two rows of a table with given margins usually differ in many places -/

noncomputable section
namespace BallsStrip
open Finset
open scoped Classical

variable {R K : Type} [Fintype R] [Fintype K]

/-- Tables with row sums r and column sums c. -/
def tab (r : R → ℕ) (c : K → ℕ) : Finset (R → K → Bool) :=
  univ.filter fun X => (∀ i, ∑ j, (X i j).toNat = r i) ∧ ∀ j, ∑ i, (X i j).toNat = c j

lemma mem_tab {r : R → ℕ} {c : K → ℕ} {X : R → K → Bool} :
    X ∈ tab r c ↔ (∀ i, ∑ j, (X i j).toNat = r i) ∧ ∀ j, ∑ i, (X i j).toNat = c j := by
  simp [tab]

/-- The number of places where rows i and j differ. -/
def disc (X : R → K → Bool) (i j : R) : ℕ := ∑ u, if X i u ≠ X j u then 1 else 0

/-! ## The switch of four entries -/

def sw (i k : R) (u v : K) (X : R → K → Bool) : R → K → Bool :=
  fun a b => if a = i ∨ a = k then X a (Equiv.swap u v b) else X a b

lemma sw_sw (i k : R) (u v : K) (X : R → K → Bool) : sw i k u v (sw i k u v X) = X := by
  funext a b
  unfold sw
  split_ifs <;> simp

lemma sw_mem {r : R → ℕ} {c : K → ℕ} {X : R → K → Bool} (hX : X ∈ tab r c) {i k : R} {u v : K}
    (h1 : X i u = true) (h2 : X i v = false) (h3 : X k u = false) (h4 : X k v = true) :
    sw i k u v X ∈ tab r c := by
  rw [mem_tab] at hX ⊢
  have hik : i ≠ k := by rintro rfl; simp_all
  have huv : u ≠ v := by rintro rfl; simp_all
  constructor
  · intro a
    rw [← hX.1 a]
    unfold sw
    by_cases h : a = i ∨ a = k
    · simp only [h, if_true]
      exact Equiv.sum_comp (Equiv.swap u v) fun b => (X a b).toNat
    · simp only [h, if_false]
  · intro b
    rw [← hX.2 b]
    by_cases hb : b = u ∨ b = v
    · rw [← Equiv.sum_comp (Equiv.swap i k) fun a => (X a b).toNat]
      refine sum_congr rfl fun a _ => ?_
      unfold sw
      by_cases hai : a = i
      · subst hai
        rcases hb with rfl | rfl <;> simp [h1, h2, h3, h4]
      · by_cases hak : a = k
        · subst hak
          rcases hb with rfl | rfl <;> simp [h1, h2, h3, h4]
        · simp [hai, hak, Equiv.swap_apply_of_ne_of_ne hai hak]
    · push Not at hb
      refine sum_congr rfl fun a _ => ?_
      unfold sw
      rw [Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
      simp

lemma sw_disc {X : R → K → Bool} {i j k : R} {u v : K} (hij : i ≠ j) (hjk : j ≠ k) :
    disc (sw i k u v X) i j ≤ disc X i j + 2 := by
  have h : ∀ b, (if sw i k u v X i b ≠ sw i k u v X j b then 1 else 0) ≤
      (if X i b ≠ X j b then 1 else 0) + ((if b = u then 1 else 0) + if b = v then 1 else 0) := by
    intro b
    by_cases hb : b = u
    · simp only [hb, if_true]; split_ifs <;> omega
    · by_cases hb' : b = v
      · simp only [hb', if_true]; split_ifs <;> omega
      · unfold sw
        rw [Equiv.swap_apply_of_ne_of_ne hb hb']
        simp [hij.symm, hjk]
  unfold disc
  refine (sum_le_sum fun b _ => h b).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  simp

/-- The four entries can be switched. -/
def Pat (i j : R) (X : R → K → Bool) (k : R) (u v : K) : Prop :=
  (X i u = true ∧ X j u = true ∧ X k u = false) ∧ (X i v = false ∧ X j v = false ∧ X k v = true)

def lows (r : R → ℕ) (c : K → ℕ) (i j : R) (t : ℕ) : Finset (R → K → Bool) :=
  (tab r c).filter fun X => disc X i j ≤ t

lemma forward_backward (r : R → ℕ) (c : K → ℕ) {i j : R} (hij : i ≠ j) (t : ℕ) :
    ∑ X ∈ lows r c i j t, ∑ k, ∑ u, ∑ v, (if Pat i j X k u v then 1 else 0) ≤
      #(lows r c i j (t + 2)) * (Fintype.card R * (t + 2) ^ 2) := by
  have h1 : ∀ k u v, ∑ X ∈ lows r c i j t, (if Pat i j X k u v then 1 else 0) ≤
      ∑ X ∈ lows r c i j (t + 2),
        (if X i u ≠ X j u then 1 else 0) * (if X i v ≠ X j v then 1 else 0) := by
    intro k u v
    have e : ∀ X : R → K → Bool, (if X i u ≠ X j u then 1 else 0) * (if X i v ≠ X j v then 1 else 0) =
        if X i u ≠ X j u ∧ X i v ≠ X j v then 1 else 0 := by
      intro X; split_ifs <;> simp_all
    simp only [e]
    rw [← sum_filter, ← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    refine card_le_card_of_injOn (sw i k u v) ?_ ?_
    · intro X hX
      simp only [coe_filter, Set.mem_setOf_eq, lows, mem_filter] at hX ⊢
      obtain ⟨⟨hX, hd⟩, ⟨a1, a2, a3⟩, b1, b2, b3⟩ := hX
      have hjk : j ≠ k := by rintro rfl; simp_all
      have hik : i ≠ k := by rintro rfl; simp_all
      refine ⟨⟨sw_mem hX a1 b1 a3 b3, (sw_disc hij hjk).trans (by omega)⟩, ?_⟩
      unfold sw
      simp [hij.symm, hjk, a1, a2, b1, b2]
    · intro X _ Y _ h
      have := congrArg (sw i k u v) h
      simpa [sw_sw] using this
  calc _ = ∑ k, ∑ u, ∑ v, ∑ X ∈ lows r c i j t, (if Pat i j X k u v then 1 else 0) := by
        rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
    _ ≤ ∑ k : R, ∑ u, ∑ v, ∑ X ∈ lows r c i j (t + 2),
        (if X i u ≠ X j u then 1 else 0) * (if X i v ≠ X j v then 1 else 0) :=
        sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun v _ => h1 k u v
    _ = ∑ X ∈ lows r c i j (t + 2), Fintype.card R * (disc X i j) ^ 2 := by
        rw [sum_const, card_univ, smul_eq_mul, mul_sum]
        rw [← mul_sum, ← mul_sum]
        congr 1
        rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
        refine sum_congr rfl fun X _ => ?_
        unfold disc
        rw [sq, sum_mul_sum]
    _ ≤ _ := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun X hX => ?_
        have := (mem_filter.1 hX).2
        gcongr

/-- Many switches are possible when rows i and j differ in few places. -/
lemma many_switches {r : R → ℕ} {c : K → ℕ} {X : R → K → Bool} (hX : X ∈ tab r c) (i j : R)
    {g n M w : ℝ} (n0 : 0 < n) (g0 : 0 < g) (g1 : g ≤ 1) (hR : (Fintype.card R : ℝ) ≤ n)
    (hr : g * n ≤ r i) (hc : ∀ u, g * n ≤ Fintype.card R - c u) (hM : ∀ k, (r i : ℝ) - r k ≤ M)
    (hM0 : 0 ≤ M)
    (hd : (disc X i j : ℝ) ≤ w) (hw : w + 2 + M ≤ g ^ 2 * n / 4) :
    g ^ 4 * n ^ 3 / 8 ≤ ∑ k, ∑ u, ∑ v, (if Pat i j X k u v then (1 : ℝ) else 0) := by
  rw [mem_tab] at hX
  obtain ⟨h1, h2⟩ := hX
  set a : R → ℝ := fun k => ∑ u, if X i u = true ∧ X j u = true ∧ X k u = false then (1 : ℝ) else 0
  set b : R → ℝ := fun k => ∑ v, if X i v = false ∧ X j v = false ∧ X k v = true then (1 : ℝ) else 0
  have hab : ∀ k, ∑ u, ∑ v, (if Pat i j X k u v then (1 : ℝ) else 0) = a k * b k := by
    intro k
    simp only [a, b]
    rw [sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    unfold Pat
    split_ifs <;> simp_all
  have r1 : ∀ k, (r k : ℝ) = ∑ u, ((X k u).toNat : ℝ) := by
    intro k; rw [← h1 k]; push_cast; rfl
  have hdr : (disc X i j : ℝ) = ∑ u, if X i u ≠ X j u then (1 : ℝ) else 0 := by
    unfold disc; push_cast; rfl
  have a0 : ∀ k, 0 ≤ a k := fun k => sum_nonneg fun u _ => by split_ifs <;> norm_num
  have le1 : ∀ k, a k ≤ b k + (M + w) := by
    intro k
    have : a k + r k ≤ r i + b k + disc X i j := by
      rw [r1, r1, hdr]
      simp only [a, b]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      cases X i u <;> cases X j u <;> cases X k u <;> simp
    linarith [hM k]
  set A : ℝ := ∑ u, if X i u = true ∧ X j u = true then (1 : ℝ) else 0
  have hA : g * n / 2 ≤ A := by
    have : (r i : ℝ) ≤ A + disc X i j := by
      rw [r1, hdr]
      simp only [A]
      rw [← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      cases X i u <;> cases X j u <;> simp
    have h3 : g ^ 2 * n / 4 ≤ g * n / 2 := by nlinarith [mul_pos g0 n0]
    linarith
  have hS : g ^ 2 * n ^ 2 / 2 ≤ ∑ k, a k := by
    have : ∑ k, a k = ∑ u, (if X i u = true ∧ X j u = true then (1 : ℝ) else 0) *
        (Fintype.card R - c u) := by
      simp only [a]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      have hh : (Fintype.card R : ℝ) - c u = ∑ k, (1 - ((X k u).toNat : ℝ)) := by
        rw [sum_sub_distrib, ← h2 u]; push_cast; simp
      rw [hh, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      cases X i u <;> cases X j u <;> cases X k u <;> simp
    rw [this]
    calc g ^ 2 * n ^ 2 / 2 = g * n / 2 * (g * n) := by ring
      _ ≤ A * (g * n) := by gcongr
      _ ≤ _ := by
        simp only [A]
        rw [sum_mul]
        refine sum_le_sum fun u _ => ?_
        have := hc u
        split_ifs <;> linarith
  have w0 : 0 ≤ w := le_trans (Nat.cast_nonneg _) hd
  have hsq : (∑ k, a k) ^ 2 ≤ n * ∑ k, a k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset R)) (f := a)
    rw [card_univ] at this
    refine this.trans ?_
    gcongr
  rw [sum_congr rfl fun k _ => hab k]
  have h5 : ∑ k, a k ^ 2 - (M + w) * ∑ k, a k ≤ ∑ k, a k * b k := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    nlinarith [a0 k, le1 k]
  refine le_trans ?_ h5
  set S := ∑ k, a k
  have h6 : S ^ 2 / n ≤ ∑ k, a k ^ 2 := by
    rw [div_le_iff₀ n0]; linarith
  have h7 : g ^ 2 * n / 4 ≤ S / n - (M + w) := by
    have : g ^ 2 * n / 2 ≤ S / n := by
      rw [le_div_iff₀ n0]; nlinarith
    linarith
  calc g ^ 4 * n ^ 3 / 8 = g ^ 2 * n ^ 2 / 2 * (g ^ 2 * n / 4) := by ring
    _ ≤ S * (S / n - (M + w)) := by
        refine mul_le_mul hS h7 (by positivity) (le_trans (by positivity) hS)
    _ = S ^ 2 / n - (M + w) * S := by ring
    _ ≤ _ := by linarith

/-- Halving: few differences are rare. -/
lemma halve (r : R → ℕ) (c : K → ℕ) {i j : R} (hij : i ≠ j)
    {g n M : ℝ} (n0 : 0 < n) (g0 : 0 < g) (g1 : g ≤ 1) (hR : (Fintype.card R : ℝ) ≤ n)
    (hr : g * n ≤ r i) (hc : ∀ u, g * n ≤ Fintype.card R - c u) (hM : ∀ k, (r i : ℝ) - r k ≤ M)
    (hM0 : 0 ≤ M) (t : ℕ) (hw : t + 2 + M ≤ g ^ 2 * n / 4) :
    2 * (#(lows r c i j t) : ℝ) ≤ #(lows r c i j (t + 2)) := by
  have h1 : (#(lows r c i j t) : ℝ) * (g ^ 4 * n ^ 3 / 8) ≤
      #(lows r c i j (t + 2)) * (Fintype.card R * (t + 2) ^ 2) := by
    have h := forward_backward r c hij t
    have h' : (∑ X ∈ lows r c i j t, ∑ k, ∑ u, ∑ v, (if Pat i j X k u v then (1 : ℝ) else 0)) ≤
      #(lows r c i j (t + 2)) * (Fintype.card R * (t + 2) ^ 2) := by exact_mod_cast h
    refine le_trans ?_ h'
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨hX, hd⟩ := mem_filter.1 hX
    exact many_switches hX i j n0 g0 g1 hR hr hc hM hM0 (by exact_mod_cast hd) hw
  have h2 : (Fintype.card R : ℝ) * (t + 2) ^ 2 ≤ g ^ 4 * n ^ 3 / 16 := by
    have : ((t : ℝ) + 2) ^ 2 ≤ (g ^ 2 * n / 4) ^ 2 := by gcongr; linarith
    calc _ ≤ n * (g ^ 2 * n / 4) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have p : 0 < g ^ 4 * n ^ 3 / 16 := by positivity
  refine le_of_mul_le_mul_right ?_ p
  linarith

lemma few (r : R → ℕ) (c : K → ℕ) {i j : R} (hij : i ≠ j)
    {g n M : ℝ} (n0 : 0 < n) (g0 : 0 < g) (g1 : g ≤ 1) (hR : (Fintype.card R : ℝ) ≤ n)
    (hr : g * n ≤ r i) (hc : ∀ u, g * n ≤ Fintype.card R - c u) (hM : ∀ k, (r i : ℝ) - r k ≤ M)
    (hM0 : 0 ≤ M) (k : ℕ) : ∀ (t : ℕ), (t + 2 * k + M ≤ g ^ 2 * n / 4) →
    2 ^ k * (#(lows r c i j t) : ℝ) ≤ #(tab r c) := by
  induction k with
  | zero =>
    intro t _
    simp only [pow_zero, one_mul]
    exact_mod_cast card_le_card (filter_subset _ _)
  | succ k ih =>
    intro t ht
    push_cast at ht
    have h1 := ih (t + 2) (by push_cast; linarith)
    have h2 := halve r c hij n0 g0 g1 hR hr hc hM hM0 t (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc _ = 2 ^ k * (2 * (#(lows r c i j t) : ℝ)) := by ring
      _ ≤ 2 ^ k * #(lows r c i j (t + 2)) := by gcongr
      _ ≤ _ := h1

end BallsStrip
