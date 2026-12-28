module

public import Review.Tikhomirov.SingleVector
public import Review.Tikhomirov.Nets.Matrix

@[expose] public section

/-!
# The Euclidean norm of `Defs.lean` and Mathlib's `EuclideanSpace`

`Defs.lean` writes the Euclidean norm of a plain function `x : ι → ℝ` as
`l2norm x = √(∑ x_i²)`; the net lemmas of `Nets/` are stated in
`EuclideanSpace ℝ (Fin n)`. This file is the bridge: `l2norm x` is the norm of
`WithLp.toLp 2 x`, hence the triangle inequality and homogeneity for `l2norm`,
and `l2norm (A.mulVec x)` is the norm of `Matrix.toEuclideanLin A` at
`WithLp.toLp 2 x`.

It also records the decomposition used in the proof of Proposition 3.6
(TeX 437, 465-466): `(B + s 1 1ᵀ) x = (B - p 1 1ᵀ) x + (s + p) (∑ x_i) 1`.
-/

namespace Tikhomirov.Compressible

noncomputable section

section L2

variable {ι : Type*} [Fintype ι]

theorem l2norm_eq_norm (x : ι → ℝ) :
    l2norm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold l2norm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show x i ^ 2 = |x i| ^ 2
  exact (sq_abs (x i)).symm

theorem l2norm_nonneg (x : ι → ℝ) : 0 ≤ l2norm x :=
  Real.sqrt_nonneg _

theorem l2norm_add_le (x y : ι → ℝ) : l2norm (x + y) ≤ l2norm x + l2norm y := by
  simp only [l2norm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y)

theorem l2norm_sub_le (x y : ι → ℝ) : l2norm (x - y) ≤ l2norm x + l2norm y := by
  simp only [l2norm_eq_norm]
  exact norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y)

theorem l2norm_sub_comm (x y : ι → ℝ) : l2norm (x - y) = l2norm (y - x) := by
  simp only [l2norm_eq_norm]
  exact norm_sub_rev (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y)

theorem l2norm_triangle (x y z : ι → ℝ) :
    l2norm (x - z) ≤ l2norm (x - y) + l2norm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by
    rw [sub_add_sub_cancel]
  rw [h]
  exact l2norm_add_le _ _

theorem abs_l2norm_sub_le (x y : ι → ℝ) : |l2norm x - l2norm y| ≤ l2norm (x - y) := by
  simp only [l2norm_eq_norm]
  exact abs_norm_sub_norm_le (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y)

theorem l2norm_smul (c : ℝ) (x : ι → ℝ) : l2norm (c • x) = |c| * l2norm x := by
  simp only [l2norm_eq_norm]
  exact norm_smul c (WithLp.toLp 2 x : EuclideanSpace ℝ ι)

end L2

/-- The Euclidean norm of a constant vector of `ℝ^m`. -/
theorem l2norm_const (m : ℕ) (c : ℝ) : l2norm (fun _ : Fin m => c) = |c| * Real.sqrt m := by
  unfold l2norm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (m : ℝ) * c ^ 2 = c ^ 2 * m from mul_comm _ _, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

theorem mem_sphere_iff {n : ℕ} {x : Fin n → ℝ} : x ∈ sphere n ↔ l2norm x = 1 :=
  (Real.sqrt_eq_one (x := ∑ i, x i ^ 2)).symm

/-- The sphere `S^{n-1}` is nonempty for `n ≥ 1`. -/
theorem sphere_nonempty {n : ℕ} (hn : 1 ≤ n) : (sphere n).Nonempty := by
  have h0 : 0 < n := hn
  refine ⟨fun j => if j = (⟨0, h0⟩ : Fin n) then 1 else 0, ?_⟩
  show ∑ j : Fin n, (if j = (⟨0, h0⟩ : Fin n) then (1 : ℝ) else 0) ^ 2 = 1
  rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin n)]
  · rw [ite_eq_left rfl, one_pow]
  · intro j _ hj
    rw [ite_eq_right hj, zero_pow two_ne_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `l2norm (A x)` is the norm of `Matrix.toEuclideanLin A` at `x`. -/
theorem l2norm_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    l2norm (A.mulVec x) = ‖Matrix.toEuclideanLin A (WithLp.toLp 2 x)‖ :=
  (l2norm_eq_norm (A.mulVec x)).trans rfl

/-- `(B + s 1 1ᵀ) x = (B - p 1 1ᵀ) x + (s + p) (∑ x_i) 1` (TeX 437, 465). -/
theorem shiftMat_mulVec_eq {m n : ℕ} (s p : ℝ) (M : Fin m → Fin n → Bool) (x : Fin n → ℝ) :
    (shiftMat s M).mulVec x
      = (shiftMat (-p) M).mulVec x + fun _ => (s + p) * ∑ j, x j := by
  funext k
  rw [Pi.add_apply, shiftMat_mulVec, shiftMat_mulVec]
  ring

end

end Tikhomirov.Compressible
