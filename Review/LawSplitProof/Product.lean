module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A product of factors near one, to second order. -/

@[expose] public section
noncomputable section
namespace JSS.Split

open Finset

/-- The second elementary symmetric sum. -/
def pairs {J : ℕ} (x : Fin J → ℝ) : ℝ := ∑ i, ∑ l, if i < l then x i * x l else 0

theorem pairs_succ {J : ℕ} (x : Fin (J+1) → ℝ) :
    pairs x = pairs (fun i : Fin J => x i.castSucc) + (∑ i : Fin J, x i.castSucc) * x (Fin.last J) := by
  unfold pairs
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc,Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_true]
  have h (l : Fin J) : ¬ Fin.last J < l.castSucc := not_lt.mpr (Fin.le_last _)
  simp [h,sum_add_distrib,sum_mul]

theorem product_second {J : ℕ} (x : Fin J → ℝ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx : ∀ i, |x i| ≤ d) :
    |∏ i, (1 + x i) - 1| ≤ 2^J * d ∧ |∏ i, (1 + x i) - 1 - ∑ i, x i| ≤ 2^J * d^2 ∧
      |∏ i, (1 + x i) - 1 - ∑ i, x i - pairs x| ≤ 2^J * d^3 := by
  induction J with
  | zero => simp [pairs,hd]
  | succ J ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun i => x i.castSucc) (fun i => hx _)
    rw [pairs_succ,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
    set P := ∏ i : Fin J, (1 + x i.castSucc)
    set S := ∑ i : Fin J, x i.castSucc
    set T := pairs fun i : Fin J => x i.castSucc
    set y := x (Fin.last J)
    have hy : |y| ≤ d := hx _
    have hJ : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
    have step {u z c : ℝ} (hu : |u| ≤ 2^J * (c * d)) (hz : |z| ≤ 2^J * c) (_hc : 0 ≤ c) :
        |u + y * z| ≤ 2^(J+1) * (c * d) := by
      calc |u + y * z| ≤ |u| + |y| * |z| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ 2^J * (c * d) + d * (2^J * c) := add_le_add hu (mul_le_mul hy hz (abs_nonneg _) hd)
        _ = _ := by ring
    have hP : |P| ≤ 2^J * 1 := by
      have : ∀ i : Fin J, |1 + x i.castSucc| ≤ 2 := fun i =>
        (abs_add_le _ _).trans (by have := hx i.castSucc; rw [abs_one]; linarith)
      rw [mul_one,abs_prod]
      exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => this i).trans (by simp)
    refine ⟨?_,?_,?_⟩
    · have := step (c := 1) (u := P - 1) (z := P) (by linarith) hP zero_le_one
      rw [one_mul] at this
      convert this using 2
      ring
    · have := step (c := d) (u := P - 1 - S) (z := P - 1) (by rw [← sq]; exact h2) h1 hd
      rw [← sq] at this
      convert this using 2
      ring
    · have := step (c := d^2) (u := P - 1 - S - T) (z := P - 1 - S)
        (by rw [← pow_succ]; exact h3) h2 (sq_nonneg d)
      rw [← pow_succ] at this
      convert this using 2
      ring

end JSS.Split
