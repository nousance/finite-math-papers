module

public import Review.ExpansionProof.ExpansionStatement
public import Review.ExpansionProof.CoreExpansion

@[expose] public section

/-! # Deterministic closure, witnesses and localized rank events -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Module Finset
open scoped Classical
open FiniteMath.Review.ExpansionIndex

variable {m l k s t a b : ℕ} {D : Bool} {B ρ p r : ℝ}
  {V W : Core.Space m} {x : Sample m l}

def witnessed (D : Bool) (B : ℝ) (k : ℕ) (x : Sample m l) : Prop :=
  ∃ w : Witness D B m k, occurs (space w) x

def eitherSide (D : Bool) (B : ℝ) (a b : ℕ) (x : Sample m l) : Prop :=
  witnessed D B a x ∨ witnessed D B b (transpose x)

/-- A bounded-support occurrence below the fair mass threshold. -/
def missed (D : Bool) (B : ℝ) (s : ℕ) (x : Sample m l) : Prop :=
  ∃ U : Supported D m s, fair U.val < B ∧ occurs U.val x

theorem gridSpan_le (D : Bool) (V : Core.Space m) : gridSpan D V ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2

theorem gridSpan_mono (D : Bool) (h : V ≤ W) : gridSpan D V ≤ gridSpan D W :=
  Submodule.span_mono (Set.image_mono fun _ hy => ⟨hy.1, h hy.2⟩)

theorem mem_gridSpan {y : Word m} (hy : grid D y) (hv : wordVec y ∈ V) :
    wordVec y ∈ gridSpan D V :=
  Submodule.subset_span ⟨y, ⟨hy, hv⟩, rfl⟩

theorem closed_gridSpan (D : Bool) (V : Core.Space m) : closed D (gridSpan D V) := by
  refine le_antisymm (gridSpan_le _ _) (Submodule.span_le.mpr ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact mem_gridSpan hy.1 (mem_gridSpan hy.1 hy.2)

theorem fair_gridSpan (D : Bool) (V : Core.Space m) : fair (gridSpan D V) = fair V := by
  rw [fair, fair, accepted_gridSpan]

theorem active_anti (h : V ≤ W) : active W ⊆ active V :=
  fun _ hi => mem_active.mpr (fun hv => mem_active.mp hi (h hv))

theorem active_inf (V W : Core.Space m) : active (V ⊓ W) ⊆ active V ∪ active W := by
  intro i hi
  by_contra hn
  have hn' : i ∉ active V ∧ i ∉ active W := by simpa only [mem_union, not_or] using hn
  exact mem_active.mp hi ⟨by simpa using hn'.1, by simpa using hn'.2⟩

/-- A successful grid word suffices to keep every inactive coordinate
inactive after taking the span, for either choice of alphabet. -/
theorem active_gridSpan {y : Word m} (hy : grid D y) (hV : wordVec y ∈ V) :
    active (gridSpan D V) = active V := by
  apply Subset.antisymm _ (active_anti (gridSpan_le _ _))
  intro i hi
  by_contra hin
  have hupdate (u : Fin 3) (hu : u ≠ 0) :
      wordVec (Function.update y i u) ∈ gridSpan D V := by
    apply mem_gridSpan
    · rcases hy with h | h
      · exact Or.inl h
      right
      intro j
      by_cases hj : j = i
      · simpa [hj] using hu
      · simpa [Function.update_of_ne hj] using h j
    · refine (mem_iff_of_active_eq (V := V) (y := wordVec y) ?_).mpr hV
      intro j hj
      have hne : j ≠ i := by rintro rfl; contradiction
      simp only [wordVec, vector, Function.update_of_ne hne]
  have heq : wordVec (Function.update y i 1) - wordVec (Function.update y i 2) =
      (2 : ℝ) • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst j
      norm_num [wordVec, vector, letter]
    · simp [wordVec, vector, hj]
  have hdiff := (gridSpan D V).sub_mem (hupdate 1 (by decide)) (hupdate 2 (by decide))
  rw [heq] at hdiff
  exact mem_active.mp hi (((gridSpan D V).smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hdiff)

/-- On the sign grid, a sample with a zero letter has zero weight. -/
theorem grid_of_weight_ne (hD : D = true ∨ ρ = 0) (hx : weight ρ p r x ≠ 0) :
    ∀ j, grid D (x j) := by
  intro j
  rcases hD with h | h
  · exact Or.inl h
  right
  intro i hi
  apply hx
  refine prod_eq_zero (mem_univ j) ?_
  exact prod_eq_zero (mem_univ i) (by simp [hi, h])

theorem occurs_gridSpan (hg : ∀ j, grid D (x j)) (h : occurs V x) :
    occurs (gridSpan D V) x :=
  fun j => mem_gridSpan (hg j) (h j)

theorem rank_le_of_occurs (h : occurs V x) : (realMat x).rank ≤ finrank ℝ V := by
  rw [← Matrix.finrank_span_range_col]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact h j

theorem rank_le_of_witnessed (hw : witnessed D B k x) :
    (realMat x).rank + k ≤ m := by
  obtain ⟨w, h⟩ := hw
  exact (Nat.add_le_add_right (rank_le_of_occurs h) k).trans (space_listed w).2.1

theorem rank_le_of_eitherSide {x : Sample (t + a) (t + b)} (h : eitherSide D B a b x) :
    (realMat x).rank ≤ t := by
  rcases h with h | h
  · exact Nat.le_of_add_le_add_right (rank_le_of_witnessed h)
  · have ht := rank_le_of_witnessed h
    rw [realMat_transpose, Matrix.rank_transpose] at ht
    exact Nat.le_of_add_le_add_right ht

end FiniteMath.Boundary.Expansion
end
