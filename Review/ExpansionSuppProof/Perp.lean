module

public import Review.ExpansionProof.LiftGainExtrema
public import Review.ExpansionProof.Leaders
public import Review.ExpansionProof.CorrectionFamilies
public import Review.ExpansionProof.PartitionSupport
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Planes of relations and their allowed spaces

The supplement speaks about a plane H of relations. The library speaks about
the space V of vectors satisfying all of them. This module passes between them.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction
open scoped Classical

variable {m d : ℕ}

/-- The vector satisfies every relation in H. -/
def Satisfies (H : Submodule ℝ (Fin m → ℝ)) (x : Fin m → ℝ) : Prop :=
  ∀ u ∈ H, ∑ i, u i * x i = 0

def dot (m : ℕ) : LinearMap.BilinForm ℝ (Fin m → ℝ) := dotProductBilin ℝ ℝ

theorem dot_apply (x y : Fin m → ℝ) : dot m x y = ∑ i, x i * y i := rfl

theorem dot_refl : (dot m).IsRefl := by
  intro x y h
  rw [dot_apply] at h ⊢
  rw [← h]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem dot_nondegenerate : (dot m).Nondegenerate := by
  refine LinearMap.IsRefl.nondegenerate_iff_separatingLeft dot_refl |>.mpr ?_
  intro x h
  funext i
  have := h (Pi.single i 1)
  rw [dot_apply] at this
  simpa [Pi.single_apply] using this

def perp (H : Submodule ℝ (Fin m → ℝ)) : Space m := (dot m).orthogonal H

theorem mem_perp {H : Submodule ℝ (Fin m → ℝ)} {x : Fin m → ℝ} :
    x ∈ perp H ↔ Satisfies H x := Iff.rfl

theorem finrank_perp (H : Submodule ℝ (Fin m → ℝ)) : finrank ℝ (perp H) + finrank ℝ H = m := by
  have h := LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate H
  have hle := Submodule.finrank_le H
  rw [finrank_pi, Fintype.card_fin] at h hle
  unfold perp
  omega

@[simp] theorem perp_perp (H : Submodule ℝ (Fin m → ℝ)) : perp (perp H) = H :=
  LinearMap.BilinForm.orthogonal_orthogonal dot_nondegenerate dot_refl H

/-- Planes and allowed spaces determine each other. -/
def perpEquiv (m : ℕ) : Submodule ℝ (Fin m → ℝ) ≃ Space m where
  toFun := perp
  invFun := perp
  left_inv := perp_perp
  right_inv := perp_perp

theorem perp_injective : Function.Injective (perp (m := m)) := (perpEquiv m).injective

theorem perp_le {H K : Submodule ℝ (Fin m → ℝ)} : perp H ≤ perp K ↔ K ≤ H := by
  constructor
  · intro h
    rw [← perp_perp H, ← perp_perp K]
    exact fun x hx u hu => hx u (h hu)
  · exact fun h x hx u hu => hx u (h hu)

theorem mem_active_perp {H : Submodule ℝ (Fin m → ℝ)} {i : Fin m} :
    i ∈ active (perp H) ↔ ∃ u ∈ H, u i ≠ 0 := by
  rw [mem_active, mem_perp, Satisfies]
  push Not
  refine exists_congr fun u => and_congr_right fun _ => ?_
  simp [Pi.single_apply]

theorem active_perp (H : Submodule ℝ (Fin m → ℝ)) :
    active (perp H) = univ.filter fun i => ∃ u ∈ H, u i ≠ 0 := by
  ext i
  rw [mem_active_perp, mem_filter, and_iff_right (mem_univ i)]

theorem finrank_perp_iff {H : Submodule ℝ (Fin m → ℝ)} :
    finrank ℝ (perp H) + d = m ↔ finrank ℝ H = d := by
  have := finrank_perp H
  omega

/-- The normalized fair mass of a plane of relations. -/
def beta (H : Submodule ℝ (Fin m → ℝ)) : ℝ := 2 ^ finrank ℝ H * fair (perp H)

theorem beta_eq_half {H : Submodule ℝ (Fin m → ℝ)} (h : finrank ℝ H = d) :
    beta H = 1/2 ↔ fair (perp H) = cutoff d := by
  rw [beta, h, cutoff, pow_succ, one_div_pow]
  field_simp

theorem half_lt_beta {H : Submodule ℝ (Fin m → ℝ)} (h : finrank ℝ H = d) :
    1/2 < beta H ↔ cutoff d < fair (perp H) := by
  rw [beta, h, cutoff, pow_succ, one_div_pow, ← div_lt_iff₀' (by positivity)]
  field_simp

/-- A plane above the cutoff is the same as a member of the library's strict list. -/
theorem perp_mem_strict {H : Submodule ℝ (Fin m → ℝ)} :
    perp H ∈ strict m d ↔ finrank ℝ H = d ∧ 1/2 < beta H := by
  rw [strict_iff, finrank_perp_iff]
  exact and_congr_right fun h => (half_lt_beta h).symm

end FiniteMath.Boundary.Expansion.Supp
end
