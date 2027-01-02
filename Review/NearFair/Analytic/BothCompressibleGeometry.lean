module

public import Review.NearFair.Analytic.OneRow
public import Review.NearFair.Compressible.SparseNet
public import Review.NearFair.Multivariate.Elimination

@[expose] public section

/-!
# Joint supports of compressible orthonormal frames

This file makes the sparse projection and its conditioning estimate
explicit. A slightly coarser perturbation constant `d ν` suffices, since
the number of frame vectors is fixed before `ν` is chosen.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

def OrthonormalRows {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  X * X.transpose = 1

def HasCompressibleFrame (d : ℕ) (δ ν : ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ X : Matrix (Fin d) (Fin n) ℝ, OrthonormalRows X ∧
    (∀ l, X l ∈ Comp n δ ν) ∧ ∀ l, A *ᵥ X l = 0

def HasBothCompressibleFrames (d : ℕ) (δ ν : ℝ) {n : ℕ}
    (A : Fin n → Fin n → Bool) : Prop :=
  HasCompressibleFrame d δ ν (signMatrixRect A) ∧
    HasCompressibleFrame d δ ν (signMatrixRect A).transpose

theorem orthonormalRows_isometry {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : OrthonormalRows X) (w : Fin d → ℝ) :
    l2norm (X.transpose *ᵥ w) = l2norm w := by
  unfold l2norm
  congr 1
  have h := dotProduct_mulVec w X (X.transpose *ᵥ w)
  rw [mulVec_mulVec, hX, one_mulVec, ← mulVec_transpose] at h
  simpa only [dotProduct, pow_two] using h.symm

theorem orthonormalRows_lower {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : OrthonormalRows X) : Multivariate.LowerBound X 1 := by
  intro w
  rw [orthonormalRows_isometry hX, one_mul]

theorem l2norm_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (v : κ → ι → ℝ) :
    l2norm (∑ l ∈ s, v l) ≤ ∑ l ∈ s, l2norm (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2norm]
  | @insert l s hl ih =>
    simp only [sum_insert hl]
    exact (Tikhomirov.Compressible.l2norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem transpose_mulVec_norm_le {d n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (W : Matrix (Fin d) (Fin n) ℝ) (hW : ∀ l, l2norm (W l) ≤ ν) (w : Fin d → ℝ) :
    l2norm (W.transpose *ᵥ w) ≤ (d : ℝ) * ν * l2norm w := by
  have he : W.transpose *ᵥ w = ∑ l, w l • W l := by
    funext j
    simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun l _ => mul_comm (W l j) (w l)
  rw [he]
  have h := l2norm_sum_le univ (fun l => w l • W l)
  simp only [Tikhomirov.Compressible.l2norm_smul] at h
  calc _ ≤ ∑ l, |w l| * l2norm (W l) := h
    _ ≤ ∑ _l : Fin d, l2norm w * ν := by
      apply sum_le_sum
      intro l _
      calc |w l| * l2norm (W l) ≤ |w l| * ν :=
             mul_le_mul_of_nonneg_left (hW l) (abs_nonneg _)
           _ ≤ l2norm w * ν := mul_le_mul_of_nonneg_right
             (Compressible.abs_coord_le_l2norm w l) hν
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem lowerBound_perturb {d n : ℕ} {c ν : ℝ} (hν : 0 ≤ ν)
    (X U : Matrix (Fin d) (Fin n) ℝ) (hX : Multivariate.LowerBound X c)
    (hclose : ∀ l, l2norm (X l - U l) ≤ ν) :
    Multivariate.LowerBound U (c - (d : ℝ) * ν) := by
  intro w
  have he : X.transpose *ᵥ w = U.transpose *ᵥ w + (X - U).transpose *ᵥ w := by
    rw [transpose_sub, sub_mulVec]
    abel
  have htri := Tikhomirov.Compressible.l2norm_add_le (U.transpose *ᵥ w) ((X - U).transpose *ᵥ w)
  rw [← he] at htri
  have herr := transpose_mulVec_norm_le hν (X - U) hclose w
  have hlo := hX w
  nlinarith only [htri, herr, hlo]

theorem lowerBound_mono {d n : ℕ} {c c' : ℝ} {U : Matrix (Fin d) (Fin n) ℝ}
    (hU : Multivariate.LowerBound U c) (hc : c' ≤ c) : Multivariate.LowerBound U c' := by
  intro w
  exact (mul_le_mul_of_nonneg_right hc (Tikhomirov.Compressible.l2norm_nonneg w)).trans (hU w)

def projectRows {d n : ℕ} (J : Finset (Fin n)) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ := fun l => Compressible.restrictTo J (X l)

/-- The union of the sparse supports controls the orthogonal projection
of every frame vector. No choice depends on the matrix entries. -/
theorem exists_joint_support {d n : ℕ} {δ ν : ℝ} (X : Matrix (Fin d) (Fin n) ℝ)
    (hcomp : ∀ l, X l ∈ Comp n δ ν) :
    ∃ J : Finset (Fin n), (J.card : ℝ) ≤ (d : ℝ) * δ * n ∧
      (∀ l, l2norm (X l - projectRows J X l) ≤ ν) ∧
      (∀ l, l2norm (projectRows J X l) ≤ 1) := by
  classical
  choose z hsupport hclose using fun l => (hcomp l).2
  let S : Fin d → Finset (Fin n) := fun l => univ.filter (fun j => z l j ≠ 0)
  let J := univ.biUnion S
  have hout : ∀ l j, j ∉ J → z l j = 0 := by
    intro l j hj
    by_contra hz
    exact hj (mem_biUnion.mpr ⟨l, mem_univ l, mem_filter.mpr ⟨mem_univ j, hz⟩⟩)
  refine ⟨J, ?_, ?_, ?_⟩
  · calc (J.card : ℝ) ≤ ∑ l, (suppCard (z l) : ℝ) := by
           exact_mod_cast (card_biUnion_le : (univ.biUnion S).card ≤ ∑ l ∈ univ, (S l).card)
         _ ≤ ∑ _l : Fin d, δ * n := sum_le_sum fun l _ => hsupport l
         _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · intro l
    apply le_trans (b := l2norm (X l - z l)) ?_ (hclose l)
    apply Real.sqrt_le_sqrt
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ J
    · simp only [Pi.sub_apply, projectRows, Compressible.restrictTo, ite_eq_left hj,
        sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · simp only [Pi.sub_apply, projectRows, Compressible.restrictTo, ite_eq_right hj,
        hout l j hj, sub_zero, le_refl]
  · intro l
    exact (Compressible.l2norm_restrict_le J (X l)).trans
      (Tikhomirov.Compressible.mem_sphere_iff.mp (hcomp l).1).le

theorem projectRows_lower {d n : ℕ} {δ ν : ℝ} (hν : 0 ≤ ν)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) (X : Matrix (Fin d) (Fin n) ℝ)
    (hX : OrthonormalRows X) (hcomp : ∀ l, X l ∈ Comp n δ ν) :
    ∃ J : Finset (Fin n), (J.card : ℝ) ≤ (d : ℝ) * δ * n ∧
      (∀ l, l2norm (X l - projectRows J X l) ≤ ν) ∧
      (∀ l, l2norm (projectRows J X l) ≤ 1) ∧
      Multivariate.LowerBound (projectRows J X) (3 / 4) := by
  obtain ⟨J, hJ, hclose, hnorm⟩ := exists_joint_support X hcomp
  refine ⟨J, hJ, hclose, hnorm, ?_⟩
  exact lowerBound_mono (lowerBound_perturb hν X (projectRows J X)
    (orthonormalRows_lower hX) hclose) (by linarith only [hsmall])

theorem projection_tail_mono {n : ℕ} {S J : Finset (Fin n)} (hSJ : S ⊆ J)
    (x : Fin n → ℝ) :
    l2norm (x - Compressible.restrictTo J x) ≤ l2norm (x - Compressible.restrictTo S x) := by
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ J
  · simp only [Pi.sub_apply, Compressible.restrictTo, ite_eq_left hj, sub_self,
      zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · have hs : j ∉ S := fun h => hj (hSJ h)
    simp only [Pi.sub_apply, Compressible.restrictTo, ite_eq_right hj, ite_eq_right hs, le_refl]

/-- Pad the joint support to one fixed size, so only `choose(n,k)`
supports enter the finite probability bound. -/
theorem exists_joint_support_exact {d n k : ℕ} {δ ν : ℝ} (hν : 0 ≤ ν)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) (hk : k ≤ n) (hfloor : ⌊(d : ℝ) * δ * n⌋₊ ≤ k)
    (X : Matrix (Fin d) (Fin n) ℝ) (hX : OrthonormalRows X)
    (hcomp : ∀ l, X l ∈ Comp n δ ν) :
    ∃ J : Finset (Fin n), J.card = k ∧
      (∀ l, l2norm (X l - projectRows J X l) ≤ ν) ∧
      (∀ l, l2norm (projectRows J X l) ≤ 1) ∧
      Multivariate.LowerBound (projectRows J X) (3 / 4) := by
  obtain ⟨S, hS, hclose, _⟩ := exists_joint_support X hcomp
  have hSk : S.card ≤ k := (Nat.le_floor hS).trans hfloor
  obtain ⟨J, hSJ, _, hJ⟩ := exists_subsuperset_card_eq (subset_univ S) hSk
    (by simpa only [card_univ, Fintype.card_fin] using hk)
  have hclose' : ∀ l, l2norm (X l - projectRows J X l) ≤ ν := fun l =>
    (projection_tail_mono hSJ (X l)).trans (hclose l)
  refine ⟨J, hJ, hclose', ?_, ?_⟩
  · intro l
    exact (Compressible.l2norm_restrict_le J (X l)).trans
      (Tikhomirov.Compressible.mem_sphere_iff.mp (hcomp l).1).le
  · exact lowerBound_mono (lowerBound_perturb hν X (projectRows J X)
      (orthonormalRows_lower hX) hclose') (by linarith only [hsmall])

end

end FiniteMath.NearFair.Analytic
