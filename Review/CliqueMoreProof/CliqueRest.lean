module

public import Review.CliqueMoreProof.CliquePlan

@[expose] public section
/-!
# Vertices attached to the core alone

A number x + f - 1 is written as a sum of exactly f powers of two. The exponents are first
m - b, m - b + 1, ... and then at most the last of these.
-/
namespace CliqueMore
open Finset

variable {b m x : ℕ}

lemma two_pow_size {x : ℕ} (hx : 0 < x) : 2^(x.size-1) ≤ x := by
  have := Nat.size_pos.mpr hx
  exact Nat.lt_size.mp (by omega)

lemma rest_pos (hx : 0 < x) (j : ℕ) : 0 < rest b m x j := by
  cases j with
  | zero => exact hx
  | succ j => simp [rest]

lemma rest_step (hx : 0 < x) (j : ℕ) :
    rest b m x (j+1) + 2^(min (m+j-b) ((rest b m x j).size-1)) = rest b m x j + 1 := by
  have h := two_pow_size (rest_pos (b := b) (m := m) hx j)
  have h2 : 2^(min (m+j-b) ((rest b m x j).size-1)) ≤ 2^((rest b m x j).size-1) :=
    Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  simp only [rest]
  omega

lemma rest_anti (hx : 0 < x) : Antitone (rest b m x) :=
  antitone_nat_of_succ_le fun j => by
    have := rest_step (b := b) (m := m) hx j
    have := Nat.two_pow_pos (min (m+j-b) ((rest b m x j).size-1))
    omega

lemma rest_sum (hx : 0 < x) (f : ℕ) :
    ∑ j ∈ range f, 2^(min (m+j-b) ((rest b m x j).size-1)) + rest b m x f = x + f := by
  induction f with
  | zero => simp [rest]
  | succ f ih =>
    have := rest_step (b := b) (m := m) hx f
    rw [sum_range_succ]; omega

/-- Vertices below a degree belong to the first group. -/
lemma chain (hx : 0 < x) (hb : b ≤ m) {j v : ℕ} (h1 : m ≤ v) (h2 : v < degree b m x j) :
    v-m < j ∧ degree b m x (v-m) = v := by
  unfold degree at *
  have h3 := min_le_left (m+j-b) ((rest b m x j).size-1)
  have h4 := min_le_right (m+j-b) ((rest b m x j).size-1)
  have h5 : v-m < j := by omega
  refine ⟨h5, ?_⟩
  have := Nat.size_le_size (rest_anti (b := b) (m := m) hx h5.le)
  rw [min_eq_left (by omega)]
  omega

lemma degree_le (hb : b ≤ m) (j : ℕ) : degree b m x j ≤ m+j := by
  have := min_le_left (m+j-b) ((rest b m x j).size-1)
  unfold degree; omega

private lemma halve {k : ℕ} (hx : 0 < x) {j : ℕ} (hk : k+1 ≤ m+j-b) (h : rest b m x j ≤ 2^(k+1)) :
    rest b m x (j+1) ≤ 2^k := by
  have p := rest_pos (b := b) (m := m) hx j
  have hs := rest_step (b := b) (m := m) hx j
  have q := Nat.two_pow_pos k
  rw [pow_succ] at h
  rcases lt_or_ge (rest b m x j) (2^k) with h1 | h1
  · have := rest_anti (b := b) (m := m) hx (Nat.le_succ j); simp only [Nat.succ_eq_add_one] at this; omega
  rcases lt_or_ge (rest b m x j) (2^k*2) with h2 | h2
  · have hz : (rest b m x j).size = k+1 :=
      le_antisymm (Nat.size_le.mpr (by rw [pow_succ]; exact h2)) (Nat.lt_size.mpr h1)
    rw [hz, min_eq_right (by omega), Nat.add_sub_cancel] at hs
    omega
  · have e : rest b m x j = 2^(k+1) := by rw [pow_succ]; omega
    rw [e, Nat.size_pow, Nat.add_sub_cancel] at hs
    rw [min_eq_right hk, pow_succ] at hs
    omega

/-- After enough steps the remainder is one. -/
theorem rest_end {z f : ℕ} (hx : 0 < x) (hb : b ≤ m) (hm : m ≤ z)
    (hu : x + (z-m) + 2^(m-b) ≤ 2^(z+1-b)) (hf : (z-m)+(z-b) ≤ f) : rest b m x f = 1 := by
  have first : ∀ j, rest b m x j < 2^(m+j-b) ∨ rest b m x j + 2^(m+j-b) = x + j + 2^(m-b) := by
    intro j
    induction j with
    | zero => right; simp [rest]
    | succ j ih =>
      have hs := rest_step (b := b) (m := m) hx j
      have e : m+(j+1)-b = m+j-b+1 := by omega
      by_cases h : rest b m x j < 2^(m+j-b)
      · left
        have := rest_anti (b := b) (m := m) hx (Nat.le_succ j)
        rw [e, pow_succ]; simp only [Nat.succ_eq_add_one] at this; omega
      · right
        have h1 := ih.resolve_left h
        have h2 : m+j-b < (rest b m x j).size := Nat.lt_size.mpr (by omega)
        rw [min_eq_left (by omega)] at hs
        rw [e, pow_succ]; omega
  have start : rest b m x (z-m) ≤ 2^(z-b) := by
    have h := first (z-m)
    rw [show m+(z-m)-b = z-b by omega] at h
    rw [show z+1-b = z-b+1 by omega, pow_succ] at hu
    omega
  have second : ∀ i ≤ z-b, rest b m x (z-m+i) ≤ 2^(z-b-i) := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      rw [← add_assoc]
      apply halve hx (by omega)
      rw [show z-b-(i+1)+1 = z-b-i by omega]
      exact ih (by omega)
  have h1 := second (z-b) le_rfl
  rw [Nat.sub_self, pow_zero] at h1
  have h2 := rest_anti (b := b) (m := m) hx hf
  have h3 := rest_pos (b := b) (m := m) hx f
  omega

end CliqueMore
