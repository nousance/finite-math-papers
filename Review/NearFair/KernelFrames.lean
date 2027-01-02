module

public import Review.NearFair.Analytic.BothCompressibleGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Actual kernel dimensions and compressible orthonormal frames

The orthonormal frames in the two-kernel estimate are obtained from the
actual matrix kernel. No frame-existence assumption is added to the rank
event. The Euclidean structure is transported through `WithLp` explicitly.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem exists_orthonormal_kernel_frame {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hrank : A.rank + d ≤ n) :
    ∃ X : Matrix (Fin d) (Fin n) ℝ,
      OrthonormalRows X ∧ (∀ l, X l ∈ sphere n) ∧ (∀ l, A *ᵥ X l = 0) := by
  classical
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let L := A.mulVecLin.comp e.toLinearMap
  let K := LinearMap.ker L
  have hrange : LinearMap.range L = LinearMap.range A.mulVecLin :=
    LinearMap.range_comp_of_range_eq_top _ e.range
  have hdim : d ≤ Module.finrank ℝ K := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, Matrix.finrank_range_mulVecLin] at h
    have he : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    change A.rank + Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at h
    rw [he] at h
    omega
  let b := stdOrthonormalBasis ℝ K
  let ix : Fin d → Fin (Module.finrank ℝ K) := Fin.castLE hdim
  let X : Matrix (Fin d) (Fin n) ℝ := fun l => WithLp.ofLp (b (ix l)).val
  have hXnorm (l : Fin d) : l2norm (X l) = 1 := by
    rw [Tikhomirov.Compressible.l2norm_eq_norm]
    change ‖(b (ix l) : EuclideanSpace ℝ (Fin n))‖ = 1
    exact b.orthonormal.norm_eq_one (ix l)
  refine ⟨X, ?_, fun l => Tikhomirov.Compressible.mem_sphere_iff.mpr (hXnorm l), ?_⟩
  · ext i j
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) (ix j) (ix i)
    change inner ℝ ((b (ix j)).val) ((b (ix i)).val) = _ at hinner
    change (X i ⬝ᵥ X j) = if i = j then 1 else 0
    change (WithLp.ofLp ((b (ix i)).val) ⬝ᵥ WithLp.ofLp ((b (ix j)).val)) = _
    have hinner' : (WithLp.ofLp ((b (ix i)).val) ⬝ᵥ WithLp.ofLp ((b (ix j)).val)) =
        if ix j = ix i then (1 : ℝ) else 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] using hinner
    rw [hinner']
    have hi : Function.Injective ix := Fin.castLE_injective hdim
    simp only [hi.eq_iff, eq_comm]
  · intro l
    exact (b (ix l)).property

theorem hasCompressibleFrame_of_no_incompressible {m n d : ℕ} {δ ν : ℝ}
    (W : Fin m → Fin n → Bool) (hrank : (signMatrixRect W).rank + d ≤ n)
    (hinc : ¬HasIncompressibleKernel δ ν W) :
    HasCompressibleFrame d δ ν (signMatrixRect W) := by
  obtain ⟨X, hX, hsphere, hker⟩ := exists_orthonormal_kernel_frame (signMatrixRect W) hrank
  refine ⟨X, hX, ?_, hker⟩
  intro l
  by_contra hc
  exact hinc ⟨X l, ⟨hsphere l, hc⟩, hker l⟩

theorem rank_defect_kernel_cases {n d : ℕ} {δ ν : ℝ}
    (W : Fin n → Fin n → Bool) (hrank : (signMatrixRect W).rank + d ≤ n) :
    HasIncompressibleKernel δ ν W ∨
      HasIncompressibleKernel δ ν (fun j i => W i j) ∨
        (HasCompressibleFrame d δ ν (signMatrixRect W) ∧
          HasCompressibleFrame d δ ν (signMatrixRect (fun j i => W i j))) := by
  classical
  by_cases hr : HasIncompressibleKernel δ ν W
  · exact Or.inl hr
  by_cases hl : HasIncompressibleKernel δ ν (fun j i => W i j)
  · exact Or.inr (Or.inl hl)
  refine Or.inr (Or.inr ⟨hasCompressibleFrame_of_no_incompressible W hrank hr,
    hasCompressibleFrame_of_no_incompressible (fun j i => W i j) ?_ hl⟩)
  have ht : signMatrixRect (fun j i => W i j) = (signMatrixRect W).transpose := rfl
  rw [ht, Matrix.rank_transpose]
  exact hrank

end

end NearFair
