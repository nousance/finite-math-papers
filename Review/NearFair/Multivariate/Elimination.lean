module

public import Review.NearFair.Compressible.NetPoint
public import Review.Tikhomirov.Reduction.BernMat

@[expose] public section

/-! # Stable elimination of one coordinate in a small-ball system -/

namespace NearFair.Multivariate

open Tikhomirov Finset Matrix

noncomputable section

def LowerBound {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (c : ℝ) : Prop :=
  ∀ w : Fin d → ℝ, c * l2norm w ≤ l2norm (U.transpose *ᵥ w)

def BoxEvent {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (z : Fin d → ℝ)
    (t : ℝ) (v : Fin m → Bool) : Prop :=
  ∀ l, |TailSmallBall.signSum (U l) v - z l| ≤ t

theorem row_norm_ge {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ} {c : ℝ}
    (hU : LowerBound U c) (r : Fin d) : c ≤ l2norm (U r) := by
  have h := hU (Pi.single r 1)
  have he : U.transpose *ᵥ Pi.single r (1 : ℝ) = U r := by
    ext j
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [he, Tikhomirov.Compressible.mem_sphere_iff.mp (Reduction.single_mem_sphere r), mul_one] at h
  exact h

def pivotRatio {d m : ℕ} (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) (l : Fin d) : ℝ :=
  U (r.succAbove l) j / U r j

def elimRows {d m : ℕ} (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  fun l => U (r.succAbove l) - pivotRatio r j U l • U r

def liftWeights {d : ℕ} (r : Fin (d + 1)) (a w : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.insertNth r (-(∑ l, a l * w l)) w

theorem norm_liftWeights_ge {d : ℕ} (r : Fin (d + 1)) (a w : Fin d → ℝ) :
    l2norm w ≤ l2norm (liftWeights r a w) := by
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_succAbove (fun i => liftWeights r a w i ^ 2) r]
  simp only [liftWeights, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  nlinarith [sq_nonneg (-(∑ l, a l * w l))]

theorem elimRows_transpose_mulVec {d m : ℕ} (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) (w : Fin d → ℝ) :
    (elimRows r j U).transpose *ᵥ w = U.transpose *ᵥ liftWeights r (pivotRatio r j U) w := by
  funext k
  change (∑ l, elimRows r j U l k * w l) = ∑ l, U l k * liftWeights r (pivotRatio r j U) w l
  rw [Fin.sum_univ_succAbove _ r]
  simp only [liftWeights, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp only [elimRows, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib]
  rw [mul_neg, mul_sum]
  have he : (∑ l, pivotRatio r j U l * U r k * w l) =
      ∑ l, U r k * (pivotRatio r j U l * w l) := by
    apply sum_congr rfl
    intro l _
    ring
  rw [he]
  ring

theorem elimRows_lower {d m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (r : Fin (d + 1)) (j : Fin m) (U : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hU : LowerBound U c) : LowerBound (elimRows r j U) c := by
  intro w
  rw [elimRows_transpose_mulVec]
  exact (mul_le_mul_of_nonneg_left (norm_liftWeights_ge r _ w) hc).trans (hU _)

theorem elimRows_zero_pivot {d m : ℕ} (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) (hpivot : U r j ≠ 0) (l : Fin d) :
    elimRows r j U l j = 0 := by
  simp only [elimRows, pivotRatio, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_cancel₀ _ hpivot, sub_self]

theorem pivotRatio_le {d m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (r : Fin (d + 1)) (j : Fin m) (U : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hrow : ∀ l, l2norm (U l) ≤ 1) (hpivot : κ ≤ |U r j|) (l : Fin d) :
    |pivotRatio r j U l| ≤ 1 / κ := by
  have hcoord := (Compressible.abs_coord_le_l2norm (U (r.succAbove l)) j).trans (hrow _)
  rw [pivotRatio, abs_div]
  exact div_le_div₀ zero_le_one hcoord hκ hpivot

theorem elimRows_norm_le {d m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (r : Fin (d + 1)) (j : Fin m) (U : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hrow : ∀ l, l2norm (U l) ≤ 1) (hpivot : κ ≤ |U r j|) (l : Fin d) :
    l2norm (elimRows r j U l) ≤ 1 + 1 / κ := by
  have h := Tikhomirov.Compressible.l2norm_sub_le (U (r.succAbove l))
    (pivotRatio r j U l • U r)
  rw [Tikhomirov.Compressible.l2norm_smul] at h
  have hmul := mul_le_mul (pivotRatio_le hκ r j U hrow hpivot l) (hrow r)
    (Real.sqrt_nonneg _) (by positivity : 0 ≤ 1 / κ)
  change l2norm (elimRows r j U l) ≤ _ at h
  nlinarith [hrow (r.succAbove l)]

end

end NearFair.Multivariate
