module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Balanced columns: moments and the covariance of the edge weights -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset
open scoped Classical

/-- The balanced binary columns of length m. -/
abbrev Bal (m : ℕ) : Type := {x : Fin m → Bool // #{i | x i = true} = m / 2}

/-- The sign of an entry. -/
def sg {m : ℕ} (x : Bal m) (i : Fin m) : ℝ := if x.1 i then 1 else -1

variable {m : ℕ}

theorem sg_sq (x : Bal m) (i : Fin m) : sg x i * sg x i = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_sum (hm : Even m) (x : Bal m) : ∑ i, sg x i = 0 := by
  have e : ∀ i, sg x i = 2 * (if x.1 i then (1 : ℝ) else 0) - 1 := fun i => by unfold sg; split_ifs <;> norm_num
  simp only [e]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, x.2]
  obtain ⟨q, rfl⟩ := hm
  rw [show (q + q) / 2 = q by omega]; simp; ring

/-- Permuting the positions. -/
def pm (σ : Equiv.Perm (Fin m)) : Bal m ≃ Bal m where
  toFun x := ⟨fun i => x.1 (σ i), Eq.trans (card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun _ _ _ _ h => σ.injective h)
      fun i hi => ⟨σ.symm i, by simpa using hi, by simp⟩) x.2⟩
  invFun x := ⟨fun i => x.1 (σ.symm i), Eq.trans (card_bij (fun i _ => σ.symm i) (fun i hi => by simpa using hi) (fun _ _ _ _ h => σ.symm.injective h)
      fun i hi => ⟨σ i, by simpa using hi, by simp⟩) x.2⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

theorem sg_pm (σ : Equiv.Perm (Fin m)) (x : Bal m) (i : Fin m) : sg (pm σ x) i = sg x (σ i) := rfl

/-- The number of balanced columns. -/
def Nb (m : ℕ) : ℝ := ((Fintype.card (Bal m) : ℕ) : ℝ)

theorem two (hm : Even m) (h2 : 4 ≤ m) {i j : Fin m} (hij : i ≠ j) : ∑ x : Bal m, sg x i * sg x j = -Nb m / (m - 1) := by
  have sym : ∀ k ∈ univ.erase i, ∑ x : Bal m, sg x i * sg x k = ∑ x : Bal m, sg x i * sg x j := by
    intro k hk
    have ki := ne_of_mem_erase hk
    rw [← (pm (Equiv.swap j k)).sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [sg_pm, sg_pm, Equiv.swap_apply_of_ne_of_ne hij ki.symm, Equiv.swap_apply_right]
  have tot : ∑ k ∈ univ.erase i, ∑ x : Bal m, sg x i * sg x k = -Nb m := by
    rw [sum_comm]
    have : ∀ x : Bal m, ∑ k ∈ univ.erase i, sg x i * sg x k = -1 := fun x => by
      have h := sg_sum hm x
      rw [← add_sum_erase _ _ (mem_univ i)] at h
      rw [← mul_sum]; linear_combination sg x i * h - sg_sq x i
    simp [this, Nb]
  rw [sum_congr rfl sym, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)] at tot
  have m0 : (m : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ m := by exact_mod_cast h2
                                  linarith
  rw [eq_div_iff m0, ← tot]; push_cast; ring

theorem four (hm : Even m) (h2 : 4 ≤ m) {i j k l : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∑ x : Bal m, sg x i * sg x j * (sg x k * sg x l) = 3 * Nb m / ((m - 1) * (m - 3)) := by
  set S := (((univ : Finset (Fin m)).erase i).erase j).erase k with hS
  have sym : ∀ t ∈ S, ∑ x : Bal m, sg x i * sg x j * (sg x k * sg x t) = ∑ x : Bal m, sg x i * sg x j * (sg x k * sg x l) := by
    intro t ht
    simp only [hS, mem_erase, mem_univ, and_true] at ht
    obtain ⟨tk, tj, ti⟩ := ht
    rw [← (pm (Equiv.swap l t)).sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [sg_pm, sg_pm, sg_pm, sg_pm, Equiv.swap_apply_of_ne_of_ne hil (Ne.symm ti), Equiv.swap_apply_of_ne_of_ne hjl (Ne.symm tj),
      Equiv.swap_apply_of_ne_of_ne hkl (Ne.symm tk), Equiv.swap_apply_right]
  have mj : j ∈ (univ : Finset (Fin m)).erase i := by simp [hij.symm]
  have mk : k ∈ ((univ : Finset (Fin m)).erase i).erase j := by simp [hik.symm, hjk.symm]
  have cS : #S = m - 3 := by rw [hS, card_erase_of_mem mk, card_erase_of_mem mj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
  have tot : ∑ t ∈ S, ∑ x : Bal m, sg x i * sg x j * (sg x k * sg x t) = 3 * Nb m / (m - 1) := by
    rw [sum_comm]
    have : ∀ x : Bal m, ∑ t ∈ S, sg x i * sg x j * (sg x k * sg x t) = -(sg x j * sg x k + sg x i * sg x k + sg x i * sg x j) := fun x => by
      have h := sg_sum hm x
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ mj, ← add_sum_erase _ _ mk, ← hS] at h
      rw [← mul_sum, ← mul_sum]
      linear_combination sg x i * sg x j * sg x k * h - sg x j * sg x k * sg_sq x i - sg x i * sg x k * sg_sq x j - sg x i * sg x j * sg_sq x k
    simp only [this]
    rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib, two hm h2 hjk, two hm h2 hik, two hm h2 hij]; ring
  rw [sum_congr rfl sym, sum_const, cS, nsmul_eq_mul, Nat.cast_sub (by omega)] at tot
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h2
  have m1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have m3 : (m : ℝ) - 3 ≠ 0 := by linarith
  push_cast at tot
  rw [eq_div_iff (mul_ne_zero m1 m3)]
  rw [eq_div_iff m1] at tot
  linear_combination tot

/-- The edge weight X_ij = x_i x_j + 1/(m-1), zero on the diagonal. -/
def Xe (i j : Fin m) (x : Bal m) : ℝ := if i = j then 0 else sg x i * sg x j + 1 / (m - 1)

theorem Xe_comm (i j : Fin m) (x : Bal m) : Xe i j x = Xe j i x := by
  unfold Xe; simp only [eq_comm (a := i)]; split_ifs <;> ring

theorem Xe_row (hm : Even m) (h2 : 4 ≤ m) (i : Fin m) (x : Bal m) : ∑ j, Xe i j x = 0 := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have h := sg_sum hm x
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have m0 : (m : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ m := by exact_mod_cast h2
                                  linarith
  have e : ∑ j ∈ univ.erase i, Xe i j x = ∑ j ∈ univ.erase i, (sg x i * sg x j + 1 / (m - 1)) :=
    sum_congr rfl fun j hj => by rw [Xe, if_neg (ne_of_mem_erase hj).symm]
  rw [e, sum_add_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Xe, if_pos rfl]
  push_cast
  rw [mul_one_div_cancel m0]
  linear_combination sg x i * h - sg_sq x i

/-- γ = m (m - 2) / ((m - 1) (m - 3)). -/
def gam (m : ℕ) : ℝ := m * (m - 2) / ((m - 1) * (m - 3))

/-- The covariance of two edge weights: three values, for equal edges, edges with one common vertex and disjoint edges. -/
theorem cov (hm : Even m) (h2 : 4 ≤ m) {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l) :
    ∑ x : Bal m, Xe i j x * Xe k l x = Nb m * ((3 / ((m - 1) * (m - 3)) - 1 / (m - 1) ^ 2) +
      (-(1 / (m - 1)) - 3 / ((m - 1) * (m - 3))) * ((if i = k then 1 else 0) + (if i = l then 1 else 0) + (if j = k then 1 else 0) + (if j = l then 1 else 0)) +
      gam m * ((if i = k then 1 else 0) * (if j = l then 1 else 0) + (if i = l then 1 else 0) * (if j = k then 1 else 0))) := by
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h2
  have m1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have m3 : (m : ℝ) - 3 ≠ 0 := by linarith
  have e : ∑ x : Bal m, Xe i j x * Xe k l x = ∑ x : Bal m, sg x i * sg x j * (sg x k * sg x l) - Nb m / (m - 1) ^ 2 := by
    simp only [Xe, if_neg hij, if_neg hkl]
    have : ∀ x : Bal m, (sg x i * sg x j + 1 / ((m : ℝ) - 1)) * (sg x k * sg x l + 1 / (m - 1)) =
        sg x i * sg x j * (sg x k * sg x l) + 1 / (m - 1) * (sg x i * sg x j) + 1 / (m - 1) * (sg x k * sg x l) + (1 / (m - 1)) ^ 2 := fun x => by ring
    simp only [this]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, two hm h2 hij, two hm h2 hkl]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Bal m) : ℕ) : ℝ) = Nb m from rfl]; field_simp; ring
  rw [e]
  have one : ∑ x : Bal m, (1 : ℝ) = Nb m := by simp [Nb]
  by_cases a : i = k
  · subst a
    by_cases b : j = l
    · subst b
      have : ∀ x : Bal m, sg x i * sg x j * (sg x i * sg x j) = 1 := fun x => by linear_combination sg x j * sg x j * sg_sq x i + sg_sq x j
      simp only [this, one, if_neg hij, if_neg hij.symm, if_true, gam]; field_simp; ring
    · have : ∀ x : Bal m, sg x i * sg x j * (sg x i * sg x l) = sg x j * sg x l := fun x => by linear_combination sg x j * sg x l * sg_sq x i
      simp only [this, two hm h2 b, if_neg hkl, if_neg hij.symm, if_neg b, if_true]; field_simp; ring
  · by_cases b : i = l
    · subst b
      by_cases c : j = k
      · subst c
        have : ∀ x : Bal m, sg x i * sg x j * (sg x j * sg x i) = 1 := fun x => by linear_combination sg x j * sg x j * sg_sq x i + sg_sq x j
        simp only [this, one, if_neg hij, if_neg hij.symm, if_true, gam]; field_simp; ring
      · have : ∀ x : Bal m, sg x i * sg x j * (sg x k * sg x i) = sg x j * sg x k := fun x => by linear_combination sg x j * sg x k * sg_sq x i
        simp only [this, two hm h2 c, if_neg a, if_neg c, if_neg hij.symm, if_true]; field_simp; ring
    · by_cases c : j = k
      · subst c
        have : ∀ x : Bal m, sg x i * sg x j * (sg x j * sg x l) = sg x i * sg x l := fun x => by linear_combination sg x i * sg x l * sg_sq x j
        simp only [this, two hm h2 b, if_neg hij, if_neg b, if_neg hkl, if_true]; field_simp; ring
      · by_cases f : j = l
        · subst f
          have : ∀ x : Bal m, sg x i * sg x j * (sg x k * sg x j) = sg x i * sg x k := fun x => by linear_combination sg x i * sg x k * sg_sq x j
          simp only [this, two hm h2 a, if_neg a, if_neg b, if_neg c, if_true]; field_simp; ring
        · rw [four hm h2 hij a b c f hkl]
          simp only [if_neg a, if_neg b, if_neg c, if_neg f]; field_simp; ring

/-- The covariance acts on the edge space by a scalar: a tight frame. Ordered pairs, so every edge counts twice. -/
theorem tight (hm : Even m) (h2 : 4 ≤ m) (k l : Fin m) (x : Bal m) :
    ∑ i, ∑ j, (∑ y : Bal m, Xe i j y * Xe k l y) * Xe i j x = 2 * (Nb m * gam m) * Xe k l x := by
  by_cases hkl : k = l
  · subst hkl; simp [Xe]
  set c2 : ℝ := 3 / ((m - 1) * (m - 3)) - 1 / (m - 1) ^ 2 with hc2
  set c1 : ℝ := -(1 / (m - 1)) - 3 / ((m - 1) * (m - 3)) with hc1
  have e : ∀ i j, (∑ y : Bal m, Xe i j y * Xe k l y) * Xe i j x = Nb m * (c2 * Xe i j x + c1 * (((if i = k then 1 else 0) * Xe i j x + (if i = l then 1 else 0) * Xe i j x) +
      ((if j = k then 1 else 0) * Xe i j x + (if j = l then 1 else 0) * Xe i j x)) +
      gam m * ((if i = k then 1 else 0) * ((if j = l then 1 else 0) * Xe i j x) + (if i = l then 1 else 0) * ((if j = k then 1 else 0) * Xe i j x))) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [Xe]
    · rw [cov hm h2 hij hkl, ← hc2, ← hc1]; ring
  simp only [e]
  have r1 := Xe_row hm h2 (x := x)
  have r2 : ∀ j, ∑ i, Xe i j x = 0 := fun j => by rw [← r1 j]; exact sum_congr rfl fun i _ => Xe_comm _ _ _
  simp only [← mul_sum, sum_add_distrib]
  have s1 : ∀ k, ∑ i, ((if i = k then 1 else 0) * ∑ j, Xe i j x) = 0 := fun k => by simp [r1]
  have s2 : ∀ k, ∑ i, ∑ j, ((if j = k then 1 else 0) * Xe i j x) = 0 := fun k => by simp [r2]
  have s3 : ∀ k l, ∑ i, ((if i = k then 1 else 0) * ∑ j, ((if j = l then 1 else 0) * Xe i j x)) = Xe k l x := fun k l => by simp
  rw [s1, s1, s2, s2, s3, s3, Xe_comm l k]
  simp only [r1, sum_const_zero]; ring

/-- The sum of the squared norms, which gives the dimension m (m - 3) / 2. -/
theorem norms (hm : Even m) (h2 : 4 ≤ m) : ∑ i : Fin m, ∑ j : Fin m, ∑ y : Bal m, Xe i j y * Xe i j y = 2 * (Nb m * gam m) * (m * (m - 3) / 2) := by
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast h2
  have m1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have m3 : (m : ℝ) - 3 ≠ 0 := by linarith
  have e : ∀ i j : Fin m, ∑ y : Bal m, Xe i j y * Xe i j y = Nb m * (1 - 1 / (m - 1) ^ 2) * (1 - if i = j then 1 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [Xe]
    · rw [cov hm h2 hij hij, if_neg hij, if_neg (Ne.symm hij)]; simp only [if_true, gam]; field_simp; ring
  simp only [e, ← mul_sum]
  have : ∑ i : Fin m, ∑ j : Fin m, (1 - if i = j then (1 : ℝ) else 0) = m * (m - 1) := by simp [sum_sub_distrib]; ring
  rw [this, gam]; field_simp; ring

end DiagonalWide
