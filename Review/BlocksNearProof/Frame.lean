module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Order.Compact

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Limits of spaces cut out by h linear conditions -/

noncomputable section
open Finset Filter Topology
open scoped Classical InnerProductSpace
namespace ChangingBlocks
namespace Near

theorem exists_limit {J : Type*} (𝒰 : Ultrafilter J) {f : J → ℝ} {C : ℝ} (h : ∀ j, |f j| ≤ C) :
    ∃ x, Tendsto f 𝒰 (𝓝 x) := by
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (𝒰.map f) (by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Filter.univ_mem' fun j => abs_le.mp (h j)))
  exact ⟨x, hx⟩

/-- Vectors z with bounded entries such that subtracting the components along them
solves the h linear conditions e. -/
theorem exists_frame {α : Type*} [Fintype α] {h : ℕ} (e : Fin h → α → ℝ) :
    ∃ z : Fin h → α → ℝ, (∀ l a, |z l a| ≤ 1) ∧ ∀ (v : α → ℝ) (k : Fin h),
      ∑ a, e k a * (v a - ∑ l, (∑ c, z l c * v c) * z l a) = 0 := by
  let e' : Fin h → EuclideanSpace ℝ α := fun k => WithLp.toLp 2 (e k)
  let S := Submodule.span ℝ (Set.range e')
  have r : Module.finrank ℝ S ≤ h := by
    have := finrank_range_le_card (R := ℝ) e'
    rwa [Fintype.card_fin] at this
  let B := stdOrthonormalBasis ℝ S
  let z : Fin h → EuclideanSpace ℝ α := fun l =>
    if k : l.1 < Module.finrank ℝ S then (B ⟨l.1, k⟩ : EuclideanSpace ℝ α) else 0
  have inn : ∀ x y : EuclideanSpace ℝ α, ⟪x, y⟫_ℝ = ∑ a, x a * y a := fun x y => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have full : ∀ x ∈ S, x = ∑ l, ⟪z l, x⟫_ℝ • z l := by
    intro x hx
    have h1 := congrArg Subtype.val (B.sum_repr' ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h1
    refine h1.symm.trans (Fintype.sum_of_injective (Fin.castLE r) (Fin.castLE_injective r) _ _ ?_ ?_)
    · intro l hl
      have : ¬ l.1 < Module.finrank ℝ S := fun k => hl ⟨⟨l.1, k⟩, rfl⟩
      simp only [z, dite_eq_right this, smul_zero]
    · intro l
      have : (Fin.castLE r l).1 < Module.finrank ℝ S := l.2
      simp only [z, dite_eq_left this]
      rfl
  refine ⟨fun l a => z l a, fun l a => ?_, fun v k => ?_⟩
  · have n1 : ‖z l‖ ≤ 1 := by
      by_cases k : l.1 < Module.finrank ℝ S
      · simp only [z, dite_eq_left k]
        exact (B.orthonormal.1 ⟨l.1, k⟩).le
      · simp only [z, dite_eq_right k, norm_zero]; exact zero_le_one
    have := PiLp.norm_apply_le (z l) a
    rw [Real.norm_eq_abs] at this
    exact this.trans n1
  · let v' : EuclideanSpace ℝ α := WithLp.toLp 2 v
    have h1 := full (e' k) (Submodule.subset_span ⟨k, rfl⟩)
    have h2 : ⟪e' k, v'⟫_ℝ = ∑ l, ⟪z l, e' k⟫_ℝ * ⟪z l, v'⟫_ℝ := by
      conv_lhs => rw [h1]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_left, RCLike.conj_to_real]
    rw [inn] at h2
    simp only [mul_sub, Finset.sum_sub_distrib]
    refine sub_eq_zero.mpr (h2.trans ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inn, inn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    change z l a * e k a * ∑ c, z l c * v c = _
    ring

/-- The common zeros of h linear conditions still have codimension at most h in the limit. -/
theorem frames {α J : Type*} [Fintype α] (𝒰 : Ultrafilter J) {h : ℕ} (e : J → Fin h → α → ℝ) :
    ∃ w : Fin h → α → ℝ, ∀ v : α → ℝ, (∀ k, ∑ a, w k a * v a = 0) →
      ∃ V : J → α → ℝ, (∀ a, Tendsto (fun j => V j a) 𝒰 (𝓝 (v a))) ∧
        ∀ j k, ∑ a, e j k a * V j a = 0 := by
  choose z hz ez using fun j => exists_frame (e j)
  choose w hw using fun (l : Fin h) (a : α) => exists_limit 𝒰 (f := fun j => z j l a) (fun j => hz j l a)
  refine ⟨w, fun v hv => ⟨fun j a => v a - ∑ l, (∑ c, z j l c * v c) * z j l a, fun a => ?_,
    fun j k => ez j v k⟩⟩
  have : v a = v a - ∑ l, (∑ c, w l c * v c) * w l a := by
    rw [Finset.sum_eq_zero fun l _ => by rw [hv l, zero_mul], sub_zero]
  conv => rhs; rw [this]
  refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun l _ => ?_)
  exact (tendsto_finsetSum _ fun c _ => (hw l c).mul_const _).mul (hw l a)

end Near
end ChangingBlocks
