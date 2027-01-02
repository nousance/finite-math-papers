module

public import Review.UniformCorank.Statement

@[expose] public section

namespace NearFair.General

open Finset UniformCorank

theorem assocStirling_eq_zero_of_lt_twice (s j : ℕ) (h : s < 2 * j) :
    assocStirling s j = 0 := by
  induction s using Nat.strong_induction_on generalizing j with
  | ind s ih =>
    cases s with
    | zero => cases j <;> simp_all
    | succ s =>
      cases s with
      | zero => exact assocStirling_one j
      | succ s =>
        cases j with
        | zero => omega
        | succ j =>
          rw [show s + 1 + 1 = s + 2 by omega, assocStirling_add_two_succ]
          rw [ih (s + 1) (by omega) (j + 1) (by omega), ih s (by omega) j (by omega)]
          simp

/-- The natural extension of the displayed paper polynomial to level zero.
At positive levels this is exactly `UniformCorank.mainCount`; at level zero
it is one, the unique partition with all blocks singleton. -/
def extendedMainCount (k n : ℕ) : ℕ :=
  ∑ j ∈ range (k + 1), assocStirling (k + j) j * n.choose (k + j)

@[simp] theorem extendedMainCount_zero (n : ℕ) : extendedMainCount 0 n = 1 := by
  simp [extendedMainCount]

@[simp] theorem extendedMainCount_empty (k : ℕ) : extendedMainCount (k + 1) 0 = 0 := by
  unfold extendedMainCount
  apply sum_eq_zero
  intro j _
  rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1 + j)]
  simp

theorem extendedMainCount_succ_eq (k n : ℕ) :
    extendedMainCount (k + 1) n = mainCount (k + 1) n := by
  have hr : range (k + 1 + 1) = insert 0 (Icc 1 (k + 1)) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  simp [extendedMainCount, mainCount, hr, assocStirling_succ_zero]

theorem choose_diagonal_balance (n k j : ℕ) :
    j * n.choose (k + j) + (k + j + 1) * n.choose (k + j + 1) =
      (n - k) * n.choose (k + j) := by
  by_cases hk : k + j ≤ n
  · have he := Nat.add_one_mul_choose_eq n (k + j)
    rw [Nat.choose_succ_succ'] at he
    have hn : n - k + k = n := Nat.sub_add_cancel (by omega)
    have hm := congrArg (fun x : ℕ => x * n.choose (k + j)) hn
    nlinarith only [he, hm]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + j),
      Nat.choose_eq_zero_of_lt (by omega : n < k + j + 1)]
    simp

theorem extendedMainCount_pascal (k n : ℕ) :
    extendedMainCount (k + 1) (n + 1) = extendedMainCount (k + 1) n +
      ∑ j ∈ range (k + 2), assocStirling (k + 1 + j) j * n.choose (k + j) := by
  unfold extendedMainCount
  rw [show k + 1 + 1 = k + 2 by omega]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show k + 1 + j = k + j + 1 by omega, Nat.choose_succ_succ']
  ring

theorem assoc_diagonal_difference (k n : ℕ) :
    (∑ j ∈ range (k + 2), assocStirling (k + 1 + j) j * n.choose (k + j)) =
      (n - k) * extendedMainCount k n := by
  let f := fun j => j * assocStirling (k + j) j * n.choose (k + j)
  let g := fun j => (k + j + 1) * assocStirling (k + j) j * n.choose (k + j + 1)
  have hf0 : f 0 = 0 := by simp [f]
  have hfk : f (k + 1) = 0 := by
    dsimp only [f]
    rw [assocStirling_eq_zero_of_lt_twice (k + (k + 1)) (k + 1) (by omega)]
    simp
  have hshift : (∑ j ∈ range (k + 1), f (j + 1)) = ∑ j ∈ range (k + 1), f j := by
    have h1 := sum_range_succ' f (k + 1)
    have h2 := sum_range_succ f (k + 1)
    simp only [hf0, hfk, add_zero] at h1 h2
    exact h1.symm.trans h2
  calc _ = ∑ j ∈ range (k + 1),
      assocStirling (k + 1 + (j + 1)) (j + 1) * n.choose (k + (j + 1)) := by
        rw [show k + 2 = (k + 1) + 1 by omega, sum_range_succ']
        simp only [assocStirling_succ_zero, zero_mul, add_zero]
    _ = ∑ j ∈ range (k + 1), (f (j + 1) + g j) := by
      apply sum_congr rfl
      intro j _
      rw [show k + 1 + (j + 1) = k + j + 2 by omega, assocStirling_add_two_succ]
      dsimp only [f, g]
      rw [show k + (j + 1) = k + j + 1 by omega]
      ring
    _ = (∑ j ∈ range (k + 1), f j) + ∑ j ∈ range (k + 1), g j := by
      rw [sum_add_distrib, hshift]
    _ = ∑ j ∈ range (k + 1), (f j + g j) := sum_add_distrib.symm
    _ = ∑ j ∈ range (k + 1), (n - k) *
        (assocStirling (k + j) j * n.choose (k + j)) := by
      apply sum_congr rfl
      intro j _
      calc f j + g j = assocStirling (k + j) j *
          (j * n.choose (k + j) + (k + j + 1) * n.choose (k + j + 1)) := by
            dsimp only [f, g]
            ring
        _ = _ := by rw [choose_diagonal_balance]; ring
    _ = _ := (mul_sum _ _ _).symm

theorem extendedMainCount_recurrence (k n : ℕ) :
    extendedMainCount (k + 1) (n + 1) = extendedMainCount (k + 1) n +
      (n - k) * extendedMainCount k n := by
  rw [extendedMainCount_pascal, assoc_diagonal_difference]

theorem extendedMainCount_eq_mainCount {k : ℕ} (hk : 0 < k) (n : ℕ) :
    extendedMainCount k n = mainCount k n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact extendedMainCount_succ_eq j n

theorem extendedMainCount_piecewise (k n : ℕ) :
    extendedMainCount k n = if k = 0 then 1 else mainCount k n := by
  cases k with
  | zero => simp
  | succ k => simp [extendedMainCount_succ_eq]

/-- The initial values and one-step recurrence uniquely determine these
numbers. The argument order of `U` is ambient size, then defect. -/
theorem eq_extendedMainCount_of_recurrence (U : ℕ → ℕ → ℕ)
    (hzero : ∀ n, U n 0 = 1)
    (hempty : ∀ k, U 0 (k + 1) = 0)
    (hrec : ∀ n k, U (n + 1) (k + 1) = U n (k + 1) + (n - k) * U n k) :
    ∀ n k, U n k = extendedMainCount k n := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rw [hzero, extendedMainCount_zero]
    | succ k => rw [hempty, extendedMainCount_empty]
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [hzero, extendedMainCount_zero]
    | succ k => rw [hrec, ih, ih, extendedMainCount_recurrence]

#print axioms extendedMainCount_recurrence
#print axioms eq_extendedMainCount_of_recurrence

end NearFair.General
