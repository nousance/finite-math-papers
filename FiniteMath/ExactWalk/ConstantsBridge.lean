module

public import FiniteMath.ExactWalk.Constants

@[expose] public section

/-!
# From probability bounds to scalar estimates

The same reverse comparison supplies both the small rank loss and a
pointwise bound on the conditional law. The latter requires only that
the second basis have at most as many columns as the first.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {p M Z ZR u : ℝ} {k r l d : ℕ}

/-- Cancel the positive mass and the fair-bit normalization. -/
theorem rank_power_le
    (hu : (1 - 2*p)^(k+r-l) * 2^k * M ≤ Z)
    (hrev : Z ≤ (2 * mergeAlpha p)^k * M) (hM : 0 < M) :
    (1 - 2*p)^(k+r-l) ≤ (mergeAlpha p)^k := by
  have h := hu.trans hrev
  rw [mul_pow, mul_comm ((2 : ℝ)^k)] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hM) (pow_pos (by norm_num) k)

/-- Bound each conditional atom by the prescribed loss divided by the
number of sign patterns on r + d independent coordinates. -/
theorem atom_le_loss (hp : 0 < p) (hle : p ≤ 1 / 32) (hr : r ≤ k)
    (hu : u ≤ (ZR / (2 * (1 - 2*p)^2)^d) / (2^(k+r) * M))
    (hrest : (1 - 2*p)^(k+r) * ZR ≤ Z)
    (hrev : Z ≤ (2 * mergeAlpha p)^k * M) (hM : 0 < M) :
    u ≤ loss p k d / 2^(r+d) := by
  have hq : 0 < 1 - 2*p := by linarith
  have hstay : (1 - 2*p)^(2*k) ≤ (1 - 2*p)^(k+r) :=
    pow_le_pow_of_le_one hq.le (by linarith) (by omega)
  have ha : 0 < (2 * mergeAlpha p)^k * M :=
    mul_pos (pow_pos (mul_pos (by norm_num) (mergeAlpha_pos p)) k) hM
  have hR : ZR ≤ (2 * mergeAlpha p)^k * M / (1 - 2*p)^(2*k) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left ha.le (pow_pos hq _) hstay)
    rw [le_div_iff₀ (pow_pos hq _), mul_comm]
    exact hrest.trans hrev
  refine hu.trans ?_
  calc
    _ ≤ (((2 * mergeAlpha p)^k * M / (1 - 2*p)^(2*k)) /
          (2 * (1 - 2*p)^2)^d) / (2^(k+r) * M) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hR (by positivity)) (by positivity)
    _ = loss p k d / 2^(r+d) := by
      simp only [loss, mul_pow, div_pow, pow_add, pow_mul]
      field_simp

end LazyWalk.Exact
