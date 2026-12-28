module

public import Review.ExpansionProof.SpanShort

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset Module
open scoped Classical Matrix

variable {m l k d s t : ℕ} {x : Sample m l}

/-- The selected columns span every complete column, including its omitted row entries. -/
def spanningColumns (x : Sample m l) (c : Fin d → Fin l) : Prop :=
  ∀ j, (realMat x).col j ∈ Submodule.span ℝ (Set.range ((realMat x).col ∘ c))

/-- Select a basis from the columns, pad to size d and use increasing order. -/
theorem exists_spanning_columns (x : Sample m l) (hrank : (realMat x).rank ≤ d) (hd : d ≤ l) :
    ∃ J : Finset (Fin l), ∃ hJ : J.card = d, spanningColumns x (J.orderEmbOfFin hJ) := by
  obtain ⟨κ, e, he, hspan, hlin⟩ := exists_linearIndependent' ℝ (realMat x).col
  have : Finite κ := Finite.of_injective _ he
  let _ := Fintype.ofFinite κ
  have hsize : (univ.image e).card ≤ d := by
    rw [card_image_of_injective _ he, card_univ, ← finrank_span_eq_card hlin, hspan,
      Matrix.finrank_span_range_col]
    exact hrank
  obtain ⟨J, hsub, hJ⟩ := exists_superset_card_eq hsize (by simpa using hd)
  refine ⟨J, hJ, ?_⟩
  intro j
  have hj : (realMat x).col j ∈ Submodule.span ℝ (Set.range ((realMat x).col ∘ e)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self j)
  refine (Submodule.span_mono ?_) hj
  rintro _ ⟨i, rfl⟩
  have hi : e i ∈ Set.range (J.orderEmbOfFin hJ) := by
    rw [range_orderEmbOfFin]
    exact hsub (mem_image_of_mem e (mem_univ i))
  obtain ⟨a, ha⟩ := hi
  exact ⟨a, congrArg (realMat x).col ha⟩

variable {r : Fin k → Fin m} {c : Fin d → Fin l} {u : Fin k → ℝ}

/-- Orthogonality to the selected columns persists on the entire horizontal strip. -/
theorem spanningColumns.normal_strip (hc : spanningColumns x c)
    (hu : normal (subSample r c x) u) : normal (subSample r id x) u := by
  have hzero (y : Fin m → ℝ)
      (hy : y ∈ Submodule.span ℝ (Set.range ((realMat x).col ∘ c))) :
      ∑ i, y (r i) * u i = 0 := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hu j
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply, add_mul, sum_add_distrib, ha, hb, add_zero]
    | smul a b _ hb => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hb, mul_zero]
  exact fun j => hzero _ (hc j)

/-- Extend a coefficient vector by zero on the omitted row labels. -/
def padRows (r : Fin k → Fin m) (u : Fin k → ℝ) : Fin m → ℝ :=
  Function.extend r u 0

theorem padRows_apply (hr : Function.Injective r) (u : Fin k → ℝ) (i : Fin k) :
    padRows r u (r i) = u i := hr.extend_apply u 0 i

theorem padRows_ne_zero (hr : Function.Injective r) (hu : u ≠ 0) : padRows r u ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact Function.ne_iff.mpr ⟨r i, by rw [padRows_apply hr]; exact hi⟩

theorem twoSupport_padRows (hr : Function.Injective r) (u : Fin k → ℝ) :
    twoSupport (padRows r u) = twoSupport u := by
  have he : (univ.filter fun i => padRows r u i ≠ 0) =
      (univ.filter fun i => u i ≠ 0).image r := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    by_cases hi : ∃ j, r j = i
    · obtain ⟨j, rfl⟩ := hi
      simp [padRows_apply hr, hr.eq_iff]
    · rw [padRows, Function.extend_apply' u (0 : Fin m → ℝ) i hi]
      exact iff_of_false (by simp) (fun ⟨j, _, hj⟩ => hi ⟨j, hj⟩)
  unfold twoSupport
  rw [he, card_image_of_injective _ hr]

theorem normal.padRows_of_strip (hu : normal (subSample r id x) u)
    (hr : Function.Injective r) : normal x (padRows r u) := by
  intro j
  rw [← sum_subset (subset_univ (univ.image r)) ?_, sum_image hr.injOn]
  · simp_rw [padRows_apply hr]
    exact hu j
  · intro i _ hi
    have hn : ¬ ∃ a, r a = i := by simpa only [mem_image, mem_univ, true_and] using hi
    rw [padRows, Function.extend_apply' u (0 : Fin m → ℝ) i hn, Pi.zero_apply, mul_zero]

/-- Every normal on a spanning restriction extends to the original matrix. -/
theorem spanningColumns.normal_extend (hc : spanningColumns x c)
    (hr : Function.Injective r) (hu : normal (subSample r c x) u) :
    normal x (padRows r u) :=
  (hc.normal_strip hu).padRows_of_strip hr

/-- A short relation on a spanning restriction gives one on the original matrix
with exactly the same number of nonzero coefficients. -/
theorem spanningColumns.rowLocal_of_restriction (hc : spanningColumns x c)
    (hr : Function.Injective r) (hlocal : rowLocal 1 s (subSample r c x)) :
    rowLocal 1 s x := by
  obtain ⟨u, hu, hne, hsize⟩ := (rowLocal_one_iff_normal _ _).mp hlocal
  exact (rowLocal_one_iff_normal _ _).mpr
    ⟨padRows r u, hc.normal_extend hr hu, padRows_ne_zero hr hne,
      (twoSupport_padRows hr u).trans_le hsize⟩

end FiniteMath.Boundary
end
