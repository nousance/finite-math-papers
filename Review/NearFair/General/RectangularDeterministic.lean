module
public import Review.NearFair.PairReduction
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- Column restriction creates a new row relation only if it lowers rank. -/
theorem rank_columnRestriction_lt_of_new_relation {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (e : Fin r → Fin n)
    (v : Fin m → ℝ) (hsmall : v ᵥ* A.submatrix id e = 0) (hfull : v ᵥ* A ≠ 0) :
    (A.submatrix id e).rank < A.rank := by
  let B := A.submatrix id e
  have hle : LinearMap.ker A.transpose.mulVecLin ≤ LinearMap.ker B.transpose.mulVecLin := by
    intro x hx
    change A.transpose *ᵥ x = 0 at hx
    change B.transpose *ᵥ x = 0
    funext j
    exact congrFun hx (e j)
  have hB : v ∈ LinearMap.ker B.transpose.mulVecLin := by
    change B.transpose *ᵥ v = 0
    simpa only [mulVec_transpose] using hsmall
  have hA : v ∉ LinearMap.ker A.transpose.mulVecLin := by
    change ¬A.transpose *ᵥ v = 0
    simpa only [mulVec_transpose] using hfull
  have hlt : LinearMap.ker A.transpose.mulVecLin < LinearMap.ker B.transpose.mulVecLin :=
    lt_of_le_not_ge hle (fun h => hA (h hB))
  have hk := Submodule.finrank_lt_finrank_of_lt hlt
  have hdA := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  have hdB := LinearMap.finrank_range_add_finrank_ker B.transpose.mulVecLin
  simp only [finrank_range_mulVecLin, rank_transpose, Module.finrank_pi,
    Fintype.card_fin] at hdA hdB
  change B.rank < A.rank
  omega

def firstColumns {m n r : ℕ} (e : Fin r → Fin n)
    (W : Fin m → Fin n → Bool) : Fin m → Fin r → Bool := fun i j => W i (e j)

theorem rank_firstColumns_le {m n r : ℕ} (e : Fin r → Fin n)
    (W : Fin m → Fin n → Bool) :
    (signMatrixRect (firstColumns e W)).rank ≤ (signMatrixRect W).rank :=
  rank_submatrix_le (signMatrixRect W) id e

theorem noProportionalCols_firstColumns {m n r : ℕ} (e : Fin r ↪ Fin n)
    (W : Fin m → Fin n → Bool) (hW : NoProportionalCols (signMatrixRect W)) :
    NoProportionalCols (signMatrixRect (firstColumns e W)) := by
  intro i j hij c hcopy
  exact hW (e i) (e j) (e.injective.ne hij) c hcopy

theorem rank_firstColumns_lt_of_copy {m n r : ℕ} (e : Fin r → Fin n)
    (W : Fin m → Fin n → Bool) (hrows : NoProportionalRows (signMatrixRect W))
    (i j : Fin m) (hij : i ≠ j) (s : Bool) (hcopy : SignedCopy (firstColumns e W) i j s) :
    (signMatrixRect (firstColumns e W)).rank < (signMatrixRect W).rank := by
  have hrel := UniformCorank.proportional_row_vecMul_eq_zero
    (signMatrixRect (firstColumns e W)) (copySign s)
    (signMatrix_rows_proportional_of_xor (firstColumns e W) s i j hcopy)
  apply rank_columnRestriction_lt_of_new_relation (signMatrixRect W) e
    (copyRelation (copySign s) i j) hrel
  intro h
  rw [copyRelation, sub_vecMul, smul_vecMul, single_one_vecMul, single_one_vecMul] at h
  exact hrows j i hij.symm (copySign s) (sub_eq_zero.mp h)

def UnrestrictedRankDefect (d : ℕ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank + d ≤ m

def SquareRetainedDefect (d m : ℕ) (W : Fin m → Fin (m + 1) → Bool) : Prop :=
  UnrestrictedRankDefect d (firstColumns Fin.castSucc W)

/-- A pair first appearing in a square restriction leaves a smaller square
with the original corank index after one copy row is removed. -/
theorem rectangular_square_cover {m n d : ℕ} (e : Fin (m + 1) ↪ Fin n)
    (W : Fin (m + 1) → Fin n → Bool) (hW : PairlessRankDefect d W) :
    PairlessRankDefect d (firstColumns e W) ∨
      PairReduction (SquareRetainedDefect d m) (firstColumns e W) := by
  let B := firstColumns e W
  by_cases hrows : NoProportionalRows (signMatrixRect B)
  · exact Or.inl ⟨by have h := rank_firstColumns_le e W; have h' := hW.1; omega,
      hrows, noProportionalCols_firstColumns e W hW.2.2⟩
  · rw [noProportionalRows_iff_no_copy (by omega : 0 < m + 1) B] at hrows
    push Not at hrows
    obtain ⟨i, j, hij, s, hs⟩ := hrows
    have hr := rank_firstColumns_lt_of_copy e W hW.2.1 i j hij s hs
    change (signMatrixRect B).rank < (signMatrixRect W).rank at hr
    have hdrop := drop_copy_rank_eq B i j hij s hs
    have hsmall := rank_firstColumns_le Fin.castSucc (dropRow j B)
    obtain ⟨i', hi'⟩ := (finSuccAboveEquiv j).surjective ⟨i, hij⟩
    have he : j.succAbove i' = i := congrArg Subtype.val hi'
    apply Or.inr
    refine ⟨j, i', s, ?_, ?_⟩
    · simpa only [he] using hs
    · change (signMatrixRect (firstColumns Fin.castSucc (dropRow j B))).rank + d ≤ m
      have hfull := hW.1
      omega

end
end NearFair.General
