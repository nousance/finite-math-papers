module

public import Review.NearFair.NearSparse.Fidelity
public import Review.NearFair.Analytic.TwoSpare
public import Review.NearFair.Analytic.OneRow

@[expose] public section

/-! # The actual pairless row-dependence event and its trichotomy -/

namespace NearFair.Pairless

open Tikhomirov Matrix Finset Compressible NearSparse
open FiniteMath.NearFair.Analytic

noncomputable section

/-- Dependent rows, with no scalar-proportional pair of distinct rows. -/
def RowDependence {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank < m ∧ NoProportionalRows (signMatrixRect W)

def HasClassLeftKernel {m n : ℕ} (K κ δ ν : ℝ) (W : Fin m → Fin n → Bool) : Prop :=
  HasClassKernel K κ δ ν (transposeEquiv (Fin m) (Fin n) W)

theorem signAction_transpose_eq_vecMul {m n : ℕ} (W : Fin m → Fin n → Bool)
    (y : Fin m → ℝ) : signAction (fun j i => W i j) y = y ᵥ* signMatrixRect W := by
  funext j
  change (∑ i, (if W i j then (1 : ℝ) else -1) * y i) =
    ∑ i, y i * (if W i j then (1 : ℝ) else -1)
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem exists_unit_left_kernel {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hW : (signMatrixRect W).rank < m) :
    ∃ y ∈ sphere m, signAction (fun j i => W i j) y = 0 := by
  obtain ⟨y, hy0, hy⟩ := exists_left_relation_of_rank_lt (signMatrixRect W) hW
  let x : Fin m → ℝ := fun i => y i / l2norm y
  refine ⟨x, Reduction.normalize_mem_sphere hy0, ?_⟩
  funext j
  change (∑ i, (if W i j then (1 : ℝ) else -1) * (y i / l2norm y)) = 0
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  have hj : (∑ i, (if W i j then (1 : ℝ) else -1) * y i) = 0 := by
    have h := congrFun hy j
    change (∑ i, y i * (if W i j then (1 : ℝ) else -1)) = 0 at h
    simpa only [mul_comm] using h
  rw [hj, zero_div]

theorem rowDependence_cover {m n : ℕ} (K κ δ ν : ℝ) (W : Fin m → Fin n → Bool)
    (hW : RowDependence W) :
    HasIncompressibleLeftKernel δ ν W ∨ HasClassLeftKernel K κ δ ν W ∨
      (NearSparse.Pairless W ∧ NearlyTwoSparseKernel κ W) := by
  obtain ⟨y, hy, hker⟩ := exists_unit_left_kernel W hW.1
  by_cases hcomp : y ∈ Comp m δ ν
  · rcases class_or_sparse_tail K κ ν y with hI | hII | ⟨S, hS, ht⟩
    · exact Or.inr (Or.inl ⟨y, hcomp, Or.inl hI, hker⟩)
    · exact Or.inr (Or.inl ⟨y, hcomp, Or.inr hII, hker⟩)
    · exact Or.inr (Or.inr ⟨hW.2, y, Tikhomirov.Compressible.mem_sphere_iff.mp hy, hker, S, hS, ht⟩)
  · exact Or.inl ⟨y, ⟨hy, hcomp⟩, (signAction_transpose_eq_vecMul W y).symm.trans hker⟩

theorem prob_classLeft_transpose (p K κ δ ν : ℝ) (m n : ℕ) :
    prob (bernMat p (Fin m) (Fin n)) (HasClassLeftKernel K κ δ ν) =
      prob (bernMat p (Fin n) (Fin m)) (HasClassKernel K κ δ ν) :=
  Reduction.prob_comp_equiv (transposeEquiv (Fin m) (Fin n)) (bernMat_transpose p)
    (HasClassKernel K κ δ ν)

theorem signMatrixRect_flip {m n : ℕ} (W : Fin m → Fin n → Bool) :
    signMatrixRect (flipMat (Fin m) (Fin n) W) = -signMatrixRect W := by
  funext i j
  cases h : W i j <;> norm_num [signMatrixRect, flipMat, h]

theorem rowDependence_flip {m n : ℕ} (W : Fin m → Fin n → Bool) :
    RowDependence (flipMat (Fin m) (Fin n) W) ↔ RowDependence W := by
  have hrank : (-signMatrixRect W).rank = (signMatrixRect W).rank := by
    simpa only [neg_one_smul] using rank_smul_of_mem_nonZeroDivisors (signMatrixRect W)
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0))
  have hrows : NoProportionalRows (-signMatrixRect W) ↔ NoProportionalRows (signMatrixRect W) := by
    change (∀ i j : Fin m, i ≠ j → ∀ c : ℝ, -(signMatrixRect W i) ≠ c • -(signMatrixRect W j)) ↔ _
    constructor
    · intro h i j hij c he
      apply h i j hij c
      rw [he, smul_neg]
    · intro h i j hij c he
      apply h i j hij c
      have hh := congrArg (fun v : Fin n → ℝ => -v) he
      simpa only [smul_neg, neg_neg] using hh
  simp only [RowDependence, signMatrixRect_flip, hrank, hrows]

theorem prob_rowDependence_flip (p : ℝ) (m n : ℕ) :
    prob (bernMat p (Fin m) (Fin n)) RowDependence =
      prob (bernMat (1 - p) (Fin m) (Fin n)) RowDependence := by
  simpa only [rowDependence_flip] using prob_bernMat_flip p (RowDependence (m := m) (n := n))

end

end NearFair.Pairless
