module
public import Review.NearFair.General.StrippingProbability
public import Review.NearFair.General.StrippingMaximal
public import Review.NearFair.General.RectangularProbability
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

theorem retainedCore_rank_eq {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) (hW : CopyStructure r c W) :
    (signMatrixRect (retainedCore r c W)).rank = (signMatrixRect W).rank := by
  have hr := rank_submatrix (signMatrixRect (copyCore r c W))
    (copyRootEquivFin r).symm (copyRootEquivFin c).symm
  exact hr.trans (copyStructure_rank_eq r c W hW)

theorem noProportionalRows_reindex {ι κ ι' κ' : Type*} (A : Matrix ι κ ℝ)
    (e : ι' ≃ ι) (f : κ' ≃ κ) (hA : NoProportionalRows A) :
    NoProportionalRows (A.submatrix e f) := by
  intro i j hij c hcopy
  apply hA (e i) (e j) (e.injective.ne hij) c
  funext k
  obtain ⟨l, rfl⟩ := f.surjective k
  exact congrFun hcopy l

theorem maximal_retainedCore_pairless {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) (hW : MaximalCopyStructure r c W) :
    NoProportionalRows (signMatrixRect (retainedCore r c W)) ∧
      NoProportionalCols (signMatrixRect (retainedCore r c W)) := by
  have hp := maximal_copyCore_pairless r c W hW
  exact ⟨noProportionalRows_reindex _ (copyRootEquivFin r).symm (copyRootEquivFin c).symm hp.1,
    noProportionalRows_reindex _ (copyRootEquivFin c).symm (copyRootEquivFin r).symm hp.2⟩

theorem retainedCore_rankDefect {m n k : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) (hW : MaximalCopyStructure r c W)
    (hk : copyDefect r ≤ k) (hrank : (signMatrixRect W).rank + k ≤ m) :
    PairlessRankDefect (k - copyDefect r) (retainedCore r c W) := by
  obtain ⟨hr, hc⟩ := maximal_retainedCore_pairless r c W hW
  refine ⟨?_, hr, hc⟩
  rw [retainedCore_rank_eq r c W hW.1]
  have ha := copyDefect_le r
  omega

/-- Simultaneous maximal copy stripping, with the actual independent retained
rank event. Every entry outside the core is charged exactly once. -/
theorem prob_maximal_structure_rank_le {m n k : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (r : CopyPartition m) (c : CopyPartition n) (hk : copyDefect r ≤ k) :
    prob (bernMat p (Fin m) (Fin n))
      (fun W => MaximalCopyStructure r c W ∧ (signMatrixRect W).rank + k ≤ m) ≤
      h ^ (m * n - (m - copyDefect r) * (n - copyDefect c)) *
        D p (k - copyDefect r) (m - copyDefect r) (n - copyDefect c) := by
  have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
    (fun W (hW : MaximalCopyStructure r c W ∧ (signMatrixRect W).rank + k ≤ m) =>
      show CopyStructure r c W ∧
        PairlessRankDefect (k - copyDefect r) (retainedCore r c W) from
        ⟨hW.1.1, retainedCore_rankDefect r c W hW.1 hk hW.2⟩)
  exact hm.trans (prob_retainedCore_completion_le hp0 hp1 hh hp hpc r c
    (PairlessRankDefect (k - copyDefect r)))

end
end NearFair.General
