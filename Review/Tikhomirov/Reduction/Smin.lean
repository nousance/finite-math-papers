module

public import Review.Tikhomirov.Prob
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The infimum in `smin` is attained; unit vectors are compressible or not

Formula (3.2) of Rudelson–Vershynin 2008, as used for formula (3.1) of
Tikhomirov's paper (TeX 342-354; item 1 of "What Theorem A needs from
Rudelson–Vershynin" in `README.md`).

* `isCompact_sphere`, `sphere_nonempty`: the unit sphere of `Fin n → ℝ`
  (`Defs.sphere`) is compact, and nonempty for `n ≥ 1`.
* `exists_sphere_l2norm_eq_smin`: for `n ≥ 1` the infimum defining `smin A` is
  attained at a point of the sphere.
* `smin_le_l2norm`: `smin A ≤ ‖A x‖₂` for every unit `x` (any `n`).
* `smin_le_iff`: for `n ≥ 1`, `smin A ≤ τ` iff `‖A x‖₂ ≤ τ` for some unit `x`.
* `comp_or_incomp`: a unit vector is in `Comp n δ ν` or in `Incomp n δ ν`.
-/

namespace Tikhomirov.Reduction

open Finset

noncomputable section

/-- The unit sphere of `Fin n → ℝ` is closed. -/
theorem isClosed_sphere (n : ℕ) : IsClosed (sphere n) := by
  unfold sphere
  exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
    continuous_const

/-- Every coordinate of a unit vector is in `[-1, 1]`. -/
theorem abs_le_one_of_mem_sphere {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ sphere n) (i : Fin n) :
    |x i| ≤ 1 := by
  have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (mem_univ i)
  have h2 : ∑ j, x j ^ 2 = 1 := hx
  rw [h2] at h1
  exact (sq_le_one_iff_abs_le_one (x i)).mp h1

/-- The unit sphere of `Fin n → ℝ` is compact. -/
theorem isCompact_sphere (n : ℕ) : IsCompact (sphere n) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_sphere n) ?_
  intro x hx i _
  exact abs_le.mp (abs_le_one_of_mem_sphere hx i)

/-- A coordinate vector is a unit vector. -/
theorem single_mem_sphere {n : ℕ} (k : Fin n) : Pi.single k (1 : ℝ) ∈ sphere n := by
  have h : ∑ i, (Pi.single k (1 : ℝ) : Fin n → ℝ) i ^ 2 = 1 := by
    rw [Fintype.sum_eq_single k]
    · rw [Pi.single_eq_same, one_pow]
    · intro i hi
      rw [Pi.single_eq_of_ne hi, zero_pow two_ne_zero]
  exact h

/-- The unit sphere of `Fin n → ℝ` is nonempty for `n ≥ 1`. -/
theorem sphere_nonempty {n : ℕ} (hn : 0 < n) : (sphere n).Nonempty :=
  ⟨Pi.single ⟨0, hn⟩ 1, single_mem_sphere _⟩

/-- The unit sphere of `Fin 0 → ℝ` is empty. -/
theorem not_mem_sphere_zero (x : Fin 0 → ℝ) : x ∉ sphere 0 := by
  intro hx
  have h : ∑ i : Fin 0, x i ^ 2 = 1 := hx
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact zero_ne_one h

/-- A sphere that has a point is in positive dimension. -/
theorem pos_of_mem_sphere {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ sphere n) : 0 < n := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  exact not_mem_sphere_zero x hx

/-- `x ↦ ‖A x‖₂` is continuous. -/
theorem continuous_l2norm_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous fun x : Fin n → ℝ => l2norm (A.mulVec x) := by
  unfold l2norm
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
  refine Continuous.pow ?_ 2
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- `smin A ≤ ‖A x‖₂` for every unit vector `x`. -/
theorem smin_le_l2norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ sphere n) : smin A ≤ l2norm (A.mulVec x) := by
  unfold smin
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, _, rfl⟩
  exact Real.sqrt_nonneg _

/-- For `n ≥ 1` the infimum in the definition of `smin` is attained: the
"standard representation" `s_min(A) = min_{x ∈ S^{n-1}} ‖A x‖₂` of TeX 307. -/
theorem exists_sphere_l2norm_eq_smin {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x ∈ sphere n, l2norm (A.mulVec x) = smin A := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere n).exists_isMinOn (sphere_nonempty hn)
    (continuous_l2norm_mulVec A).continuousOn
  refine ⟨x, hx, ?_⟩
  have hleast : IsLeast ((fun x => l2norm (A.mulVec x)) '' sphere n) (l2norm (A.mulVec x)) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.mp hmin y hy
  exact hleast.csInf_eq.symm

/-- `0 ≤ smin A` for `n ≥ 1`. -/
theorem smin_nonneg {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ smin A := by
  obtain ⟨x, _, hx⟩ := exists_sphere_l2norm_eq_smin hn A
  rw [← hx]
  exact Real.sqrt_nonneg _

/-- If `smin A ≤ τ` and `n ≥ 1` then `‖A x‖₂ ≤ τ` for some unit vector `x`. -/
theorem exists_of_smin_le {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}
    (h : smin A ≤ τ) : ∃ x ∈ sphere n, l2norm (A.mulVec x) ≤ τ := by
  obtain ⟨x, hx, hxe⟩ := exists_sphere_l2norm_eq_smin hn A
  exact ⟨x, hx, hxe.le.trans h⟩

/-- For `n ≥ 1`: `smin A ≤ τ` iff `‖A x‖₂ ≤ τ` for some unit vector `x`. -/
theorem smin_le_iff {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    smin A ≤ τ ↔ ∃ x ∈ sphere n, l2norm (A.mulVec x) ≤ τ :=
  ⟨exists_of_smin_le hn A, fun ⟨_, hx, hxle⟩ => (smin_le_l2norm A hx).trans hxle⟩

/-- A unit vector is compressible or incompressible. -/
theorem comp_or_incomp {n : ℕ} (δ ν : ℝ) {x : Fin n → ℝ} (hx : x ∈ sphere n) :
    x ∈ Comp n δ ν ∨ x ∈ Incomp n δ ν := by
  by_cases h : x ∈ Comp n δ ν
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

/-- The decomposition of the event `{smin A ≤ τ}` behind the first inequality
of formula (3.1) (TeX 346-348): for `n ≥ 1`, `smin A ≤ τ` iff `‖A x‖₂ ≤ τ` for
some compressible `x` or for some incompressible `x`. -/
theorem smin_le_iff_comp_or_incomp {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (δ ν τ : ℝ) :
    smin A ≤ τ ↔ (∃ x ∈ Comp n δ ν, l2norm (A.mulVec x) ≤ τ)
      ∨ ∃ x ∈ Incomp n δ ν, l2norm (A.mulVec x) ≤ τ := by
  rw [smin_le_iff hn]
  constructor
  · rintro ⟨x, hx, hxle⟩
    rcases comp_or_incomp δ ν hx with h | h
    · exact Or.inl ⟨x, h, hxle⟩
    · exact Or.inr ⟨x, h, hxle⟩
  · rintro (⟨x, hx, hxle⟩ | ⟨x, hx, hxle⟩)
    · exact ⟨x, hx.1, hxle⟩
    · exact ⟨x, hx.1, hxle⟩

end

end Tikhomirov.Reduction
