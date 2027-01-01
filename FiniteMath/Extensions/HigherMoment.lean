module

public import FiniteMath.Extensions.WeightedLayers

@[expose] public section

/-!
The extra moving tail for the fair symmetric count.

`interval_bound` in WeightedLayers supplies the main interval inequality.
The second inequality is its one-level analogue. Both are hypotheses here.
This file proves the comparison (Q11)–(Q12) and its net bound for any
number of columns with the stated inequalities. The lattice probability
estimates giving the linear prices and their additive errors are separate.
-/

namespace HigherMoment

noncomputable section

open Finset

def potential (u p s : ℝ) : ℝ := 33/32 * p + u/8 * s

def charge (u s y b : ℝ) : ℝ := 33/16 * y + u/4 * b - s/8

/-- Sum over the retained layers higher than u. Real nonnegative weights
include the normalized log prime factors. The old heights are c. -/
theorem retention_bounds {α : Type*} (E : Finset α) (u d h : ℝ) (width : h ≤ 2)
    (w k c : α → ℝ) (nonneg : ∀ i ∈ E, 0 ≤ w i)
    (old : ∀ i ∈ E, k i ≤ c i) :
    let b := ∑ i ∈ E, w i
    let q := ∑ i ∈ E, w i * k i
    let y := ∑ i ∈ E, w i * min (2*d) (k i - u)
    let s := ∑ i ∈ E, w i * max (c i - (u+h+2)) 0
    y ≤ q - u*b ∧ y ≤ s + 4*b ∧ y ≤ 2*d*b := by
  dsimp only
  constructor
  · rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have a := mul_le_mul_of_nonneg_left (min_le_right (2*d) (k i-u)) (nonneg i hi)
    linarith only [a]
  constructor
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have p : min (2*d) (k i-u) ≤ max (c i - (u+h+2)) 0 + 4 := by
      linarith only [min_le_right (2*d) (k i-u), old i hi, width,
        le_max_left (c i - (u+h+2)) (0 : ℝ)]
    have a := mul_le_mul_of_nonneg_left p (nonneg i hi)
    linarith only [a]
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm (2*d)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (nonneg i hi)

/-- The border decreases the distance by h. Allocate s/8 once per column. -/
theorem transition (h : ℕ) (u p p' s s' : ℝ) (y b : ℕ → ℝ)
    (hu : 0 ≤ u) (hp : p' ≤ p + 2 * ∑ i ∈ range h, y i)
    (hs : s' ≤ s + 2 * ∑ i ∈ range h, b i) :
    potential u p' s' ≤ potential (u+h) p s +
      ∑ i ∈ range h, charge u s (y i) (b i) := by
  have hb := mul_le_mul_of_nonneg_left hs hu
  unfold potential charge
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul]
  linarith only [hp, hb]

theorem last_column (s y b q : ℝ) (hs : 0 ≤ s)
    (hb : b ≤ 1) (h₁ : y ≤ q) (h₂ : y ≤ s + 4*b) :
    charge 0 s y b ≤ 63/32*q + 1 := by
  unfold charge
  linarith only [hb, h₁, h₂, hs]

theorem near_column (u s y b q : ℝ) (hu : 1 ≤ u) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (h₁ : y ≤ q-u*b) (h₂ : y ≤ s+4*b) :
    charge u s y b ≤ 63/32*q - u*b := by
  unfold charge
  linarith only [hb, h₁, h₂, hs, mul_le_mul_of_nonneg_right hu hb]

theorem far_column (u d s y b q : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hu : 32*d < u) (hq : u*b ≤ q) (hy : y ≤ 2*d*b) (hn : 0 ≤ q) :
    charge u s y b ≤ 2/3*q - u*b/4 := by
  unfold charge
  linarith only [hs, hq, hy, hn, mul_le_mul_of_nonneg_right hu.le hb]

/-- Linear part of the lower bound on negative log probability.
The near price still requires an additive error for each near column. -/
def price (u d q : ℝ) : ℝ := if u ≤ 32*d then 63/32*q else 2/3*q

theorem paid_step (h u : ℕ) (d p p' s s' : ℝ) (q y b : ℕ → ℝ)
    (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hp : p' ≤ p + 2 * ∑ i ∈ range h, y i)
    (ht : s' ≤ s + 2 * ∑ i ∈ range h, b i)
    (hb : ∀ i ∈ range h, 0 ≤ b i ∧ b i ≤ 1)
    (hq : ∀ i ∈ range h, u * b i ≤ q i)
    (hy : ∀ i ∈ range h, y i ≤ q i - u * b i ∧ y i ≤ s + 4*b i ∧ y i ≤ 2*d*b i) :
    potential u p' s' + (↑u : ℝ)/4 * (∑ i ∈ range h, b i) ≤
      potential ((↑u : ℝ)+h) p s + (∑ i ∈ range h, price u d (q i)) +
        if u = 0 then (h : ℝ) else 0 := by
  have hu : (0:ℝ) ≤ u := Nat.cast_nonneg _
  have a := transition h u p p' s s' y b hu hp ht
  have f : ∀ i ∈ range h, charge u s (y i) (b i) + (↑u : ℝ)/4 * b i ≤
      price u d (q i) + if u = 0 then (1:ℝ) else 0 := by
    intro i hi
    obtain ⟨hb₀,hb₁⟩ := hb i hi
    obtain ⟨h₁,h₂,h₃⟩ := hy i hi
    by_cases hz : u = 0
    · subst u
      have hz' : (0 : ℝ) ≤ 32*d := by linarith
      simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero, add_zero, price, ite_eq_left hz',
        ↓reduceIte] at h₁ ⊢
      exact last_column _ _ _ _ hs hb₁ h₁ h₂
    have hiu : (1:ℝ) ≤ u := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
    rw [ite_eq_right hz, add_zero]
    unfold price
    split
    · linarith only [near_column _ _ _ _ _ hiu hs hb₀ h₁ h₂, mul_nonneg hu hb₀]
    · rename_i hfar
      have hqn := (mul_nonneg hu hb₀).trans (hq i hi)
      linarith only [far_column _ _ _ _ _ _ hs hb₀ (lt_of_not_ge hfar) (hq i hi) h₃ hqn]
  have g := sum_le_sum f
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at g
  replace g : (∑ i ∈ range h, charge u s (y i) (b i)) +
      (↑u : ℝ)/4 * ∑ i ∈ range h, b i ≤
      (∑ i ∈ range h, price u d (q i)) + if u = 0 then (h : ℝ) else 0 := by
    rw [show (if u = 0 then (h : ℝ) else 0) =
      (h : ℝ) * (if u = 0 then (1 : ℝ) else 0) by split <;> simp]
    exact g
  rw [add_assoc (potential ((↑u : ℝ)+h) p s)]
  refine (add_le_add_left a _).trans ?_
  rw [add_assoc]
  exact add_le_add_right g _

end

end HigherMoment
