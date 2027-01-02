module

public import Review.NearFair.Analytic.Reflection
public import Review.NearFair.FixedSpan
public import Review.NearFair.TwoRows

@[expose] public section

/-!
# Two kernel-preserving row deletions

A matrix with one more row than columns and a nonzero right kernel has
two redundant rows. After deleting them, a normal chosen solely from the
retained matrix remains a normal of the full matrix. This is the
deterministic selection needed before applying two-row independence.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

def HasIncompressibleKernel (δ ν : ℝ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Incomp n δ ν, signMatrixRect A *ᵥ x = 0

open Classical in
def selectedIncomp (δ ν : ℝ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Fin n → ℝ :=
  if h : HasIncompressibleKernel δ ν A then Classical.choose h else 0

theorem selectedIncomp_spec {δ ν : ℝ} {m n : ℕ} {A : Fin m → Fin n → Bool}
    (hA : HasIncompressibleKernel δ ν A) :
    selectedIncomp δ ν A ∈ Incomp n δ ν ∧ signMatrixRect A *ᵥ selectedIncomp δ ν A = 0 := by
  classical
  simp only [selectedIncomp, dite_eq_left hA]
  exact Classical.choose_spec hA

theorem rank_lt_of_nonzero_kernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx0 : x ≠ 0) (hx : A *ᵥ x = 0) : A.rank < n := by
  have hk : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    intro h
    exact hx0 (congrArg Subtype.val h)
  have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hdim
  omega

theorem exists_left_relation_of_rank_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank < m) : ∃ y : Fin m → ℝ, y ≠ 0 ∧ y ᵥ* A = 0 := by
  have hk : LinearMap.ker A.transpose.mulVecLin ≠ ⊥ := by
    intro h
    have hdim := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
    rw [h] at hdim
    simp only [finrank_range_mulVecLin, rank_transpose, Module.finrank_pi,
      Fintype.card_fin, finrank_bot, add_zero] at hdim
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨y, hy0, ?_⟩
  change A.transpose *ᵥ y = 0 at hy
  simpa only [mulVec_transpose] using hy

theorem dropRow_kernel_iff {m n : ℕ} (A : Fin (m + 1) → Fin n → Bool)
    (y : Fin (m + 1) → ℝ) (hy : y ᵥ* signMatrixRect A = 0)
    {k : Fin (m + 1)} (hk : y k ≠ 0) (x : Fin n → ℝ) :
    signMatrixRect (dropRow k A) *ᵥ x = 0 ↔ signMatrixRect A *ᵥ x = 0 := by
  constructor
  · intro hx
    apply (UniformCorank.deleted_row_mulVec_eq_zero_iff (signMatrixRect A) y hy hk x).mp
    funext r
    obtain ⟨j, hj⟩ := (finSuccAboveEquiv k).surjective r
    have he : k.succAbove j = r.val := congrArg Subtype.val hj
    have hh := congrFun hx j
    change ∑ t, (if A (k.succAbove j) t then (1 : ℝ) else -1) * x t = 0 at hh
    change ∑ t, (if A r.val t then (1 : ℝ) else -1) * x t = 0
    simpa only [he] using hh
  · intro hx
    funext j
    exact congrFun hx (k.succAbove j)

theorem exists_dropRow_same_kernel {m n : ℕ} (A : Fin (m + 1) → Fin n → Bool)
    (hA : (signMatrixRect A).rank < m + 1) :
    ∃ k : Fin (m + 1), (signMatrixRect (dropRow k A)).rank = (signMatrixRect A).rank ∧
      ∀ x : Fin n → ℝ,
        signMatrixRect (dropRow k A) *ᵥ x = 0 ↔ signMatrixRect A *ᵥ x = 0 := by
  obtain ⟨y, hy0, hy⟩ := exists_left_relation_of_rank_lt (signMatrixRect A) hA
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy0
  have hker := dropRow_kernel_iff A y hy hk
  refine ⟨k, ?_, hker⟩
  apply UniformCorank.rank_eq_of_ker_mulVecLin_eq (signMatrixRect A) (signMatrixRect (dropRow k A))
  ext x
  exact hker x

/-- The same right kernel can be retained after deleting two rows. -/
theorem exists_dropTwo_same_kernel {m n : ℕ} (A : Fin (m + 2) → Fin n → Bool)
    (hA : (signMatrixRect A).rank ≤ m) :
    ∃ k : Fin (m + 2), ∃ l : Fin (m + 1),
      ∀ x : Fin n → ℝ,
        signMatrixRect (dropTwo k l A) *ᵥ x = 0 ↔ signMatrixRect A *ᵥ x = 0 := by
  obtain ⟨k, hrank, hk⟩ := exists_dropRow_same_kernel (m := m + 1) A (by omega)
  obtain ⟨l, _, hl⟩ := exists_dropRow_same_kernel (dropRow k A) (by omega)
  exact ⟨k, l, fun x => (hl x).trans (hk x)⟩

/-- An incompressible normal is selected from the retained matrix, and is
then orthogonal to both independently exposed rows. The selection itself
does not depend on those rows. -/
theorem incompKernel_selected_twoAtoms {δ ν : ℝ} {m : ℕ}
    (A : Fin (m + 2) → Fin (m + 1) → Bool)
    (hA : HasIncompressibleKernel δ ν A) :
    ∃ k : Fin (m + 2), ∃ l : Fin (m + 1),
      HasIncompressibleKernel δ ν (dropTwo k l A) ∧
        TwoAtoms k l (selectedIncomp δ ν) A := by
  obtain ⟨x, hx, hker⟩ := hA
  have hx0 : x ≠ 0 := by
    intro h
    have hsp := hx.1
    simp only [h, sphere, Set.mem_ofPred_eq, Pi.zero_apply, zero_pow (by omega : 2 ≠ 0),
      sum_const_zero, zero_ne_one] at hsp
  have hrank := rank_lt_of_nonzero_kernel (signMatrixRect A) hx0 hker
  obtain ⟨k, l, hkl⟩ := exists_dropTwo_same_kernel A (by omega)
  have hret : HasIncompressibleKernel δ ν (dropTwo k l A) := ⟨x, hx, (hkl x).mpr hker⟩
  have hsel := selectedIncomp_spec hret
  have hfull := (hkl (selectedIncomp δ ν (dropTwo k l A))).mp hsel.2
  refine ⟨k, l, hret, ?_, ?_⟩
  · have hrow := congrFun hfull (k.succAbove l)
    change ∑ j, (if A (k.succAbove l) j then (1 : ℝ) else -1) *
      selectedIncomp δ ν (dropTwo k l A) j = 0 at hrow
    exact hrow
  · have hrow := congrFun hfull k
    change ∑ j, (if A k j then (1 : ℝ) else -1) *
      selectedIncomp δ ν (dropTwo k l A) j = 0 at hrow
    exact hrow

end

end FiniteMath.NearFair.Analytic
