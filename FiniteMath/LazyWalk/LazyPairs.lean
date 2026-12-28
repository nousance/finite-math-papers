module

public import FiniteMath.LazyWalk.LazyBase
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pairs of identical columns

In rank k, take two copies of each coordinate vector. For one pair
exact cancellation has fair-sign probability 1/2 and lazy probability
(1 − 2p)² + 2p². These probabilities multiply over the k coordinates.
This forces a lower bound on any comparison base, even if the
comparison only applies above a prescribed rank threshold.
-/

noncomputable section
namespace LazyWalk

open Matrix Finset
open scoped Classical

/-- Each column of the k-dimensional identity matrix occurs twice. -/
def pairMatrix (k : ℕ) : Matrix (Fin k) (Fin k × Bool) ℚ :=
  Matrix.of fun i j => if i = j.1 then 1 else 0

theorem pair_rank (k : ℕ) : (pairMatrix k).rank = k := by
  have hs : (pairMatrix k).submatrix id (fun i => (i, false)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rfl
  have h := rank_submatrix_le (pairMatrix k) id (fun i => (i, false))
  rw [hs, Matrix.rank_one, Fintype.card_fin] at h
  exact le_antisymm ((rank_le_card_height _).trans (Fintype.card_fin k).le) h

private theorem pair_apply (k : ℕ) (v : Fin k × Bool → ℚ) (i : Fin k) :
    ((pairMatrix k).mulVec v) i = v (i, true) + v (i, false) := by
  simp [Matrix.mulVec, dotProduct, pairMatrix, Fintype.sum_prod_type,
    Finset.sum_add_distrib]

private theorem pair_indicator (k : ℕ) (v : Fin k × Bool → ℚ) :
    (if (pairMatrix k).mulVec v = 0 then (1 : ℝ) else 0) =
      ∏ i : Fin k, if v (i, true) + v (i, false) = 0 then 1 else 0 := by
  have h : (pairMatrix k).mulVec v = 0 ↔ ∀ i, v (i, true) + v (i, false) = 0 := by
    simp only [funext_iff, Pi.zero_apply, pair_apply]
  by_cases hz : (pairMatrix k).mulVec v = 0
  · simp [hz, h.mp hz]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt h.mpr hz)
    rw [ite_eq_right hz, Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)]

private theorem pair_product {D : Type} [Fintype D] (k : ℕ) (v : D → ℤ) (w : D → ℝ) :
    (∑ x : Fin k × Bool → D, (∏ i, w (x i)) *
      (if (pairMatrix k).mulVec (fun i => (v (x i) : ℚ)) = 0 then 1 else 0)) =
    (∑ a : D, ∑ b : D, w b * w a *
      (if (v b : ℚ) + (v a : ℚ) = 0 then 1 else 0)) ^ k := by
  let e := (Equiv.curry (Fin k) Bool D).trans
    (Equiv.arrowCongr (Equiv.refl (Fin k)) (Equiv.boolArrowEquivProd D))
  let g (u : D × D) := w u.2 * w u.1 *
    (if (v u.2 : ℚ) + (v u.1 : ℚ) = 0 then (1 : ℝ) else 0)
  calc
    _ = ∑ x, ∏ i, g (e x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.prod_prod_type, pair_indicator, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_bool]
      rfl
    _ = ∑ y : Fin k → D × D, ∏ i, g (y i) :=
      e.sum_comp (fun y => ∏ i, g (y i))
    _ = _ := by
      rw [← Fintype.prod_sum (fun _ : Fin k => g), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type]

private theorem pair_bit_sum (f : Bit → ℝ) : ∑ b, f b = f 0 + f 1 := by
  exact Fin.sum_univ_two f

private theorem pair_sign_zero : sign 0 = -1 := by decide

private theorem pair_sign_one : sign 1 = 1 := by decide

theorem pair_sign_mass (k : ℕ) : signMass (pairMatrix k) 0 = (1 / 2 : ℝ) ^ k := by
  have h := pair_product k sign (fun _ => 1)
  simp only [prod_const_one, one_mul, pair_bit_sum, pair_sign_zero, pair_sign_one] at h
  norm_num only [Int.cast_neg, Int.cast_one] at h
  rw [signMass, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.mul_comm, pow_mul]
  have hs : (1 / 2 : ℝ) ^ k = 2 ^ k / (2 ^ 2 : ℝ) ^ k := by
    rw [← div_pow]
    norm_num
  rw [hs]
  apply congrArg (fun z : ℝ => z / (2 ^ 2 : ℝ) ^ k)
  convert! h using 2
  · congr 1
    exact Subsingleton.elim _ _
  · split <;> rfl
  · norm_num

theorem pair_lazy_mass (p : ℝ) (k : ℕ) :
    lazyMass p (pairMatrix k) = (1 - 4*p + 6*p^2)^k := by
  have h := pair_product k jump (weight p)
  conv_rhs at h =>
    simp only [Step, Fintype.sum_option, pair_bit_sum, weight, jump, pair_sign_zero, pair_sign_one]
  unfold lazyMass
  convert! h using 2
  · congr 1
    exact Subsingleton.elim _ _
  · split <;> rfl
  · norm_num
    ring

theorem pair_lower {p γ : ℝ} {k₀ : ℕ} (h : Admits p γ k₀) :
    1 / (2 * (1 - 4*p + 6*p^2)) ≤ γ := by
  have hq : 0 < 1 - 4*p + 6*p^2 := by
    nlinarith [sq_nonneg (3*p-1)]
  have hcmp := h.2 (pairMatrix (k₀+1)) 0 (by rw [pair_rank]; exact Nat.le_succ k₀)
  rw [pair_sign_mass, pair_lazy_mass, pair_rank, ← mul_pow] at hcmp
  have hb := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k₀)
    (mul_nonneg h.1 hq.le) hcmp
  rw [div_le_iff₀ (mul_pos (by norm_num) hq)]
  linarith

end LazyWalk
