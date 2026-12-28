module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The second moment of a combination of densities whose low moments cancel
-/

noncomputable section
open Finset
open scoped Classical
namespace LostSharp

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The mean of a product over independent trials. -/
theorem sum_words {n : ℕ} (g : ι → ℝ) : ∑ x : Fin n → ι, ∏ t, g (x t) = (∑ i, g i)^n := by
  rw [Finset.sum_pow' , ]
  simp

/-- The combination of the densities ∏(1+ρ f z). -/
def combo (a : J → ℝ) (f : J → ι → ℝ) (ρ : ℝ) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∑ z, a z * ∏ t, (1 + ρ * f z (x t))

theorem second_moment {p : ι → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) (a : J → ℝ)
    {f : J → ι → ℝ} (f1 : ∀ z i, |f z i| ≤ 1) (mean : ∀ z, ∑ i, p i * f z i = 0) {L : ℕ}
    (cancel : ∀ j < L, ∀ y : Fin j → ι, ∑ z, a z * ∏ t, f z (y t) = 0)
    {ρ : ℝ} {n : ℕ} (small : n * ρ^2 ≤ 1/4) :
    ∑ x : Fin n → ι, (∏ t, p (x t)) * combo a f ρ x ^ 2 ≤
      4/3 * (∑ z, |a z|)^2 * (n * ρ^2)^L := by
  let C (z z' : J) : ℝ := ∑ i, p i * f z i * f z' i
  have C1 (z z') : |C z z'| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans p1.le)
    rw [abs_mul, abs_mul, abs_of_nonneg (p0 i)]
    have := mul_le_mul (f1 z i) (f1 z' i) (abs_nonneg _) zero_le_one
    rw [mul_one] at this
    rw [mul_assoc]
    exact mul_le_of_le_one_right (p0 i) this
  have pair (z z' : J) : ∑ x : Fin n → ι, (∏ t, p (x t)) * ((∏ t, (1 + ρ * f z (x t))) *
      ∏ t, (1 + ρ * f z' (x t))) = (1 + ρ^2 * C z z')^n := by
    simp only [← Finset.prod_mul_distrib]
    rw [sum_words fun i => p i * ((1 + ρ * f z i) * (1 + ρ * f z' i))]
    congr 1
    have e (i : ι) : p i * ((1 + ρ * f z i) * (1 + ρ * f z' i)) =
        p i + ρ * (p i * f z i) + ρ * (p i * f z' i) + ρ^2 * (p i * f z i * f z' i) := by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, mean, p1, C]
    ring
  let M (j : ℕ) : ℝ := ∑ z, ∑ z', a z * a z' * C z z' ^ j
  have M0 (j) (hj : j < L) : M j = 0 := by
    simp only [M]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z' _ => ?_
    have e (z : J) : a z * a z' * C z z' ^ j =
        ∑ y : Fin j → ι, (a z' * ∏ t, (p (y t) * f z' (y t))) * (a z * ∏ t, f z (y t)) := by
      rw [show C z z' = ∑ i, (p i * f z' i) * f z i from Finset.sum_congr rfl fun i _ => by ring,
        ← sum_words, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← Finset.mul_sum, cancel j hj, mul_zero]
  have M1 (j) : M j ≤ (∑ z, |a z|)^2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (C1 z z'))
  have total : ∑ x : Fin n → ι, (∏ t, p (x t)) * combo a f ρ x ^ 2 =
      ∑ j ∈ range (n+1), n.choose j * (ρ^2)^j * M j := by
    calc _ = ∑ x : Fin n → ι, ∑ z, ∑ z', a z * a z' * ((∏ t, p (x t)) *
          ((∏ t, (1 + ρ * f z (x t))) * ∏ t, (1 + ρ * f z' (x t)))) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [combo, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
      _ = ∑ z, ∑ z', a z * a z' * (1 + ρ^2 * C z z')^n := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [← Finset.mul_sum, pair]
      _ = ∑ z, ∑ z', ∑ j ∈ range (n+1), n.choose j * (ρ^2)^j * (a z * a z' * C z z' ^ j) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
          rw [add_comm, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [one_pow, mul_pow]
          ring
      _ = _ := by
          simp only [M, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]
  rw [total]
  set A := (∑ z, |a z|)^2
  have A0 : 0 ≤ A := sq_nonneg _
  set q := n * ρ^2 with hq
  have q0 : 0 ≤ q := by positivity
  have term (j) (hj : L ≤ j) : n.choose j * (ρ^2)^j * M j ≤ A * q^L * (1/4)^(j-L) := by
    have c : (n.choose j : ℝ) ≤ n^j := by exact_mod_cast Nat.choose_le_pow n j
    have h1 : (n.choose j : ℝ) * (ρ^2)^j ≤ q^L * (1/4)^(j-L) := by
      calc _ ≤ (n:ℝ)^j * (ρ^2)^j := mul_le_mul_of_nonneg_right c (by positivity)
        _ = q^L * q^(j-L) := by rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hj]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 small _) (by positivity)
    calc _ ≤ n.choose j * (ρ^2)^j * A := mul_le_mul_of_nonneg_left (M1 j) (by positivity)
      _ ≤ q^L * (1/4)^(j-L) * A := mul_le_mul_of_nonneg_right h1 A0
      _ = _ := by ring
  have geo (m : ℕ) : ∑ i ∈ range m, (1/4:ℝ)^i ≤ 4/3 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0:ℝ) ≤ (1/4)^m := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  calc _ ≤ ∑ j ∈ Ico L (n+1), n.choose j * (ρ^2)^j * M j := by
        rcases le_total L (n+1) with h | h
        · rw [← Finset.sum_range_add_sum_Ico _ h, Finset.sum_eq_zero fun j hj => by
            rw [M0 j (Finset.mem_range.mp hj), mul_zero], zero_add]
        · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, Finset.sum_eq_zero fun j hj => by
            rw [M0 j ((Finset.mem_range.mp hj).trans_le h), mul_zero]]
    _ ≤ ∑ j ∈ Ico L (n+1), A * q^L * (1/4)^(j-L) :=
        Finset.sum_le_sum fun j hj => term j (Finset.mem_Ico.mp hj).1
    _ = A * q^L * ∑ i ∈ range (n+1-L), (1/4:ℝ)^i := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
    _ ≤ A * q^L * (4/3) := mul_le_mul_of_nonneg_left (geo _) (by positivity)
    _ = _ := by ring

/-- The mean absolute value. -/
theorem first_moment {p : ι → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) {n : ℕ}
    (E : (Fin n → ι) → ℝ) {B : ℝ} (B0 : 0 ≤ B)
    (h : ∑ x : Fin n → ι, (∏ t, p (x t)) * E x ^ 2 ≤ B^2) :
    ∑ x : Fin n → ι, (∏ t, p (x t)) * |E x| ≤ B := by
  have pos (x : Fin n → ι) : 0 ≤ ∏ t, p (x t) := Finset.prod_nonneg fun t _ => p0 _
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun x : Fin n → ι => (∏ t, p (x t)) * |E x|) (f := fun x => ∏ t, p (x t))
    (g := fun x => (∏ t, p (x t)) * E x ^ 2) (fun x _ => pos x)
    (fun x _ => mul_nonneg (pos x) (sq_nonneg _)) (fun x _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
  rw [sum_words, p1, one_pow, one_mul] at cs
  exact abs_le_of_sq_le_sq' (cs.trans h) B0 |>.2

end LostSharp
