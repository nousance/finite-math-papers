module

public import Review.CubeSectionStrictProof.Carry
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section
/-! # The place where the digits stop -/

noncomputable section
namespace CubeStrict
open Finset FiniteMath.Verification.CubeSectionArity.ArityProof
open scoped Classical

lemma ones_high (L q : ℕ) : ∀ r < 2^L, ones (2^L * q + r) = ones q + ones r := by
  induction L with
  | zero => intro r hr; simp at hr; subst hr; simp [ones]
  | succ L ih =>
    intro r hr
    have h1 : 2^(L+1) * q + r = r%2 + 2*(2^L*q + r/2) := by rw [pow_succ]; have := Nat.mod_add_div r 2; linarith
    have h2 := ones_step (r/2) (r%2) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mod_add_div] at h2
    rw [h1, ones_step _ _ (Nat.mod_lt _ (by norm_num)), ih (r/2) (by rw [pow_succ] at hr; omega), h2]; omega

lemma ones_pos {x : ℕ} (h : 1 ≤ x) : 1 ≤ ones x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have h2 := ones_step (x/2) (x%2) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mod_add_div] at h2
    by_cases h3 : x / 2 = 0
    · have : x % 2 = 1 := by omega
      omega
    · have := ih (x/2) (by omega) (by omega)
      omega

/-- The number of controls. -/
def controls (α : ℝ) : ℕ := ⌊4 * (α⁻¹^2 - 1)⌋₊

/-- The binary digit of `α` at the place `e`. -/
def digit (α : ℝ) (e : ℕ) : ℕ := ⌊α * 2^e⌋₊ % 2

/-- The place of the `(T+1)`st one, or of the last one. -/
def stop (α : ℝ) : ℕ :=
  sSup {e | digit α e = 1 ∧ #((range e).filter fun i => digit α i = 1) ≤ 2^controls α}

lemma controls_spec {α : ℝ} (h₀ : 0 < α) : 4 < α^2 * (4 + (controls α + 1)) := by
  have h := Nat.lt_floor_add_one (4 * (α⁻¹^2 - 1))
  have h2 : 0 < α^2 := by positivity
  have h3 : α^2 * (4 * (α⁻¹^2 - 1)) = 4 - 4*α^2 := by field_simp
  have h4 := mul_lt_mul_of_pos_left h h2
  unfold controls
  linarith

lemma floor_succ {α : ℝ} (e : ℕ) : ⌊α * 2^(e+1)⌋₊ = digit α (e+1) + 2 * ⌊α * 2^e⌋₊ := by
  have := floor_shift α e 1
  unfold digit
  omega

lemma ones_digits {α : ℝ} (h₁ : α ≤ 1) (e : ℕ) :
    ones ⌊α * 2^e⌋₊ = #((range (e+1)).filter fun i => digit α i = 1) := by
  have hd : ∀ e, digit α e < 2 := fun e => Nat.mod_lt _ (by norm_num)
  induction e with
  | zero =>
    have h : ⌊α * 2^0⌋₊ ≤ 1 := by
      rw [pow_zero, mul_one]; exact (Nat.floor_le_floor h₁).trans (by simp)
    have h2 : digit α 0 = ⌊α * 2^0⌋₊ := Nat.mod_eq_of_lt (by omega)
    rw [range_one, filter_singleton, h2]
    interval_cases ⌊α * 2^0⌋₊ <;> simp [ones]
  | succ e ih =>
    rw [floor_succ, ones_step _ _ (hd _), ih, range_add_one (n := e+1), filter_insert]
    have := hd (e+1)
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), h]
    · omega

/-- Digits that are zero beyond `e` make `α 2^e` an integer. -/
lemma int_of_digits {α : ℝ} (h₀ : 0 < α) {e : ℕ} (h : ∀ i > e, digit α i ≠ 1) : α * 2^e = ⌊α * 2^e⌋₊ := by
  have h1 : ∀ d, ⌊α * 2^(e+d)⌋₊ = 2^d * ⌊α * 2^e⌋₊ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h2 : digit α (e+d+1) = 0 := by
        have := h (e+d+1) (by omega)
        have := Nat.mod_lt ⌊α * 2^(e+d+1)⌋₊ (show 0 < 2 by norm_num)
        unfold digit at *; omega
      rw [← add_assoc, floor_succ, ih, h2, pow_succ]; ring
  refine le_antisymm ?_ (Nat.floor_le (by positivity))
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (1 / (α * 2^e - ⌊α * 2^e⌋₊)) (one_lt_two : (1:ℝ) < 2)
  rw [div_lt_iff₀ (by linarith)] at hd
  have h3 := Nat.lt_floor_add_one (α * 2^(e+d))
  rw [h1] at h3
  push_cast at h3
  rw [pow_add] at h3
  linarith

lemma digit_of_int {α : ℝ} {e i n : ℕ} (h : α * 2^e = n) (hi : e < i) : digit α i ≠ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have : α * 2^(e+d+1) = ((2 * (2^d * n) : ℕ) : ℝ) := by push_cast; rw [← h, pow_succ, pow_add]; ring
  unfold digit
  rw [this, Nat.floor_natCast]
  omega

section
variable {α : ℝ} (h₀ : 0 < α)

lemma stops_finite (T : ℕ) : {e | digit α e = 1 ∧ #((range e).filter fun i => digit α i = 1) ≤ T}.Finite := by
  refine Set.Finite.of_injOn (f := fun e => #((range e).filter fun i => digit α i = 1)) (t := Set.Iic T)
    (fun e he => he.2) ?_ (Set.finite_Iic T)
  have key : ∀ e e', digit α e = 1 → e < e' → #((range e).filter fun i => digit α i = 1) <
      #((range e').filter fun i => digit α i = 1) := by
    intro e e' he h
    refine card_lt_card ⟨filter_subset_filter _ (range_mono h.le), fun h' => ?_⟩
    have := h' (mem_filter.mpr ⟨mem_range.mpr h, he⟩)
    simp at this
  intro e he e' he' h
  rcases lt_trichotomy e e' with h1 | h1 | h1
  · exact absurd h (key _ _ he.1 h1).ne
  · exact h1
  · exact absurd h (key _ _ he'.1 h1).ne'

include h₀ in
lemma exists_one (h₁ : α ≤ 1) : ∃ e, digit α e = 1 := by
  by_contra h
  push Not at h
  have h1 := int_of_digits h₀ (e := 0) fun i _ => h i
  have h3 : ⌊α * 2^0⌋₊ % 2 ≠ 1 := h 0
  have h2 : ⌊α * 2^0⌋₊ ≤ 1 := by
    rw [pow_zero, mul_one]; exact (Nat.floor_le_floor h₁).trans (by simp)
  rw [show ⌊α * 2^0⌋₊ = 0 by omega] at h1
  simp at h1; linarith

include h₀ in
lemma stop_mem (h₁ : α ≤ 1) : digit α (stop α) = 1 ∧
    #((range (stop α)).filter fun i => digit α i = 1) ≤ 2^controls α := by
  refine Nat.sSup_mem (s := {e | digit α e = 1 ∧ #((range e).filter fun i => digit α i = 1) ≤ 2^controls α})
    ?_ (stops_finite _).bddAbove
  have h := exists_one h₀ h₁
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  rw [filter_false_of_mem fun i hi => Nat.find_min h (mem_range.mp hi)]
  simp

lemma le_stop {e : ℕ} (h : digit α e = 1 ∧ #((range e).filter fun i => digit α i = 1) ≤ 2^controls α) :
    e ≤ stop α := le_csSup (stops_finite _).bddAbove h

include h₀ in
/-- The place `E` has the property used in the carry argument. -/
lemma cut_stop (h₁ : α ≤ 1) : Cut α (stop α) (2^controls α) := by
  obtain ⟨h2, h3⟩ := stop_mem h₀ h₁
  have h4 : ones ⌊α * 2^stop α⌋₊ = #((range (stop α)).filter fun i => digit α i = 1) + 1 := by
    rw [ones_digits h₁, range_add_one, filter_insert, ite_eq_left h2, card_insert_of_notMem (by simp)]
  by_cases h5 : 2^controls α ≤ #((range (stop α)).filter fun i => digit α i = 1)
  · left; omega
  · right
    refine ⟨_, int_of_digits h₀ fun i hi => ?_⟩
    by_contra hcon
    have hex : ∃ i, stop α < i ∧ digit α i = 1 := ⟨i, hi, hcon⟩
    obtain ⟨h6, h7⟩ := Nat.find_spec hex
    have h8 : (range (Nat.find hex)).filter (fun i => digit α i = 1) ⊆
        (range (stop α + 1)).filter fun i => digit α i = 1 := by
      intro l hl
      obtain ⟨hl, hl1⟩ := mem_filter.mp hl
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hl1⟩
      by_contra h9
      exact Nat.find_min hex (mem_range.mp hl) ⟨by omega, hl1⟩
    have h9 := card_le_card h8
    rw [← ones_digits h₁, h4] at h9
    have := le_stop ⟨h7, h9.trans (by omega)⟩
    omega

include h₀ in
/-- `E` is the first place with this property. -/
lemma stop_le_of_cut (h₁ : α ≤ 1) {e : ℕ} (h : Cut α e (2^controls α)) : stop α ≤ e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h2, h3⟩ := stop_mem h₀ h₁
  rcases h with h | ⟨n, hn⟩
  · rw [ones_digits h₁] at h
    have := card_le_card (filter_subset_filter (fun i => digit α i = 1) (range_mono (show e+1 ≤ stop α by omega)))
    omega
  · exact digit_of_int hn hcon h2

end

/-- Long division: another one within `⌈log₂ (b+1)⌉` places. -/
lemma rational_ones {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    n ≤ ones ⌊((a:ℝ)/b) * 2^(n * Nat.clog 2 (b+1))⌋₊ ∨ ∃ m : ℕ, ((a:ℝ)/b) * 2^(n * Nat.clog 2 (b+1)) = m := by
  set L := Nat.clog 2 (b+1)
  have hL : b + 1 ≤ 2^L := Nat.le_pow_clog (by norm_num) _
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  -- the step from `e` to `e + L`
  have step : ∀ e, (∃ m : ℕ, ((a:ℝ)/b) * 2^(e+L) = m) ∨
      ones ⌊((a:ℝ)/b) * 2^e⌋₊ + 1 ≤ ones ⌊((a:ℝ)/b) * 2^(e+L)⌋₊ := by
    intro e
    have f1 : ∀ e, ⌊((a:ℝ)/b) * 2^e⌋₊ = a * 2^e / b := by
      intro e
      rw [div_mul_eq_mul_div, ← Nat.floor_div_eq_div (K := ℝ)]; push_cast; rfl
    by_cases hr : a * 2^e % b = 0
    · left
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hr
      refine ⟨c * 2^L, ?_⟩
      have : (a:ℝ) * 2^e = b * c := by exact_mod_cast hc
      rw [pow_add, div_mul_eq_mul_div, ← mul_assoc, this]; push_cast; field_simp
    · right
      rw [f1, f1]
      set q := a * 2^e / b
      set r := a * 2^e % b
      have h1 : a * 2^e = b * q + r := (Nat.div_add_mod _ _).symm
      have h2 : a * 2^(e+L) / b = 2^L * q + r * 2^L / b := by
        rw [pow_add, ← mul_assoc, h1, add_mul, mul_assoc, Nat.mul_add_div hb]; ring
      have h3 : r < b := Nat.mod_lt _ hb
      have h4 : 1 ≤ r * 2^L / b := by
        rw [Nat.le_div_iff_mul_le hb]; nlinarith [Nat.pos_of_ne_zero hr]
      have h5 : r * 2^L / b < 2^L := by
        rw [Nat.div_lt_iff_lt_mul hb, mul_comm (2^L)]; exact Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      rw [h2, ones_high L q _ h5]
      have := ones_pos h4
      omega
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [add_mul, one_mul]
    rcases ih with ih | ⟨m, hm⟩
    · rcases step (n*L) with h | h
      · exact Or.inr h
      · left; omega
    · right; exact ⟨m * 2^L, by push_cast; rw [pow_add, ← mul_assoc, hm]⟩

/-- For `α = a/b` the place `E` is at most `(T+1) ⌈log₂ (b+1)⌉`. -/
theorem stop_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    stop ((a:ℝ)/b) ≤ (2^controls ((a:ℝ)/b) + 1) * Nat.clog 2 (b+1) := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  refine stop_le_of_cut (by positivity) ?_ (rational_ones ha hb _)
  rw [div_le_one hbR]; exact_mod_cast hab

end CubeStrict
