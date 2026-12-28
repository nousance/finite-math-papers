module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Orthogonal complements for the dot product -/

noncomputable section
namespace FiniteMath.SymmName
open Module

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The orthogonal complement for the dot product. -/
def perp (S : Submodule K (ι → K)) : Submodule K (ι → K) :=
  S.dualAnnihilator.comap (dotProductEquiv K ι).toLinearMap

theorem mem_perp {S : Submodule K (ι → K)} {h : ι → K} : h ∈ perp S ↔ ∀ v ∈ S, h ⬝ᵥ v = 0 := by
  simp [perp, Submodule.mem_dualAnnihilator]

theorem finrank_perp (S : Submodule K (ι → K)) : finrank K S + finrank K (perp S) = Fintype.card ι := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have h2 : finrank K (perp S) = finrank K S.dualAnnihilator := by
    unfold perp
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  rw [h2, h]; simp

theorem perp_perp (S : Submodule K (ι → K)) : perp (perp S) = S := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv => mem_perp.2 fun h hh => ?_) ?_
  · rw [dotProduct_comm]; exact mem_perp.1 hh v hv
  · have := finrank_perp S
    have := finrank_perp (perp S)
    omega

theorem perp_anti {S T : Submodule K (ι → K)} (h : S ≤ T) : perp T ≤ perp S :=
  fun _ hv => mem_perp.2 fun w hw => mem_perp.1 hv w (h hw)

/-- The range of `M` is the set of vectors orthogonal to the left kernel. -/
theorem mem_range_of_perp {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ K) (x : ι → K)
    (h : ∀ z : ι → K, Matrix.vecMul z M = 0 → z ⬝ᵥ x = 0) : ∃ y, M.mulVec y = x := by
  have h1 : x ∈ perp (perp (LinearMap.range M.mulVecLin)) := by
    refine mem_perp.2 fun z hz => ?_
    rw [dotProduct_comm]
    refine h z ?_
    funext j
    have := mem_perp.1 hz (M.mulVec (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    simp only [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this
  rw [perp_perp] at h1
  exact h1

end FiniteMath.SymmName
