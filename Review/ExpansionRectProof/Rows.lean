module

public import Review.ExpansionRectProof.LocalStatement
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Deleting rows without probability

All matrices have arbitrary real entries. A row in a short relation is
deleted until none remains. The retained labels are kept as a set of
labels of the original matrix.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectLocal

open Module Finset
open scoped Classical Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {I J R : Finset (Fin m)} {u : Fin m → ℝ}

theorem mem_support {i : Fin m} : i ∈ support u ↔ u i ≠ 0 := by simp [support]

theorem row_mem {i : Fin m} (hi : i ∈ I) : A.row i ∈ rowSpan A I :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem rowSpan_mono (h : I ⊆ J) : rowSpan A I ≤ rowSpan A J :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

theorem rowSpan_le {V : Submodule ℝ (Fin n → ℝ)} (h : ∀ i ∈ I, A.row i ∈ V) : rowSpan A I ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

theorem finrank_univ : finrank ℝ (rowSpan A univ) = A.rank := by
  rw [← Matrix.finrank_span_range_row, rowSpan, coe_univ, Set.image_univ]

theorem finrank_union_le (I K : Finset (Fin m)) :
    finrank ℝ (rowSpan A (I ∪ K)) ≤ finrank ℝ (rowSpan A I) + K.card := by
  have he : rowSpan A (I ∪ K) = rowSpan A I ⊔ rowSpan A K := by
    rw [rowSpan, coe_union, Set.image_union, Submodule.span_union]
    rfl
  have hk : finrank ℝ (rowSpan A K) ≤ K.card := by
    refine (finrank_span_le_card (R := ℝ) (A.row '' (K : Set (Fin m)))).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_le_of_surjective
      (fun i : K => (⟨A.row i, i, i.2, rfl⟩ : A.row '' (K : Set (Fin m))))
      (by rintro ⟨_, i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩)).trans_eq (Fintype.card_coe K)
  rw [he]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hk _)

/-- A row with nonzero coefficient lies in the span of the others. -/
theorem row_mem_erase (hu : u ᵥ* A = 0) (hs : support u ⊆ J) {i : Fin m} (hi : u i ≠ 0) :
    A.row i ∈ rowSpan A (J.erase i) := by
  have hsum : ∑ j, u j • A.row j = 0 := by
    rw [← hu]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hrest : ∑ j ∈ univ.erase i, u j • A.row j ∈ rowSpan A (J.erase i) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    by_cases hz : u j = 0
    · rw [hz, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (row_mem (mem_erase.mpr
        ⟨(mem_erase.mp hj).1, hs (mem_support.mpr hz)⟩))
  have he : u i • A.row i = -∑ j ∈ univ.erase i, u j • A.row j := by
    rw [← add_sum_erase univ _ (mem_univ i)] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hm : u i • A.row i ∈ rowSpan A (J.erase i) := he ▸ Submodule.neg_mem _ hrest
  simpa [smul_smul, inv_mul_cancel₀ hi] using Submodule.smul_mem _ (u i)⁻¹ hm

theorem rowSpan_erase (hu : u ᵥ* A = 0) (hs : support u ⊆ J) {i : Fin m} (hi : u i ≠ 0) :
    rowSpan A (J.erase i) = rowSpan A J := by
  refine le_antisymm (rowSpan_mono (erase_subset _ _)) (rowSpan_le fun j hj => ?_)
  by_cases h : j = i
  · rw [h]
    exact row_mem_erase hu hs hi
  · exact row_mem (mem_erase.mpr ⟨h, hj⟩)

theorem delete_witness {k s : ℕ} {i : Fin m} (hs : support u ⊆ R) (hu : u ᵥ* A = 0)
    (hc : (support u).card ≤ s) (hi : u i ≠ 0)
    (h : ∃ I ⊆ R.erase i, I.card ≤ k * s ∧ finrank ℝ (rowSpan A I) + k ≤ I.card) :
    ∃ I ⊆ R, I.card ≤ (k+1) * s ∧ finrank ℝ (rowSpan A I) + (k+1) ≤ I.card := by
  obtain ⟨I, hI, hk, hr⟩ := h
  have hiI : i ∉ I := fun h => (mem_erase.mp (hI h)).1 rfl
  have hiS : i ∈ support u \ I := mem_sdiff.mpr ⟨mem_support.mpr hi, hiI⟩
  refine ⟨I ∪ support u, union_subset (hI.trans (erase_subset _ _)) hs, ?_, ?_⟩
  · calc _ ≤ I.card + (support u).card := card_union_le _ _
      _ ≤ k * s + s := Nat.add_le_add hk hc
      _ = _ := by ring
  · have he : (I ∪ support u).erase i = I ∪ (support u \ I).erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj, hiI]
      · by_cases hjI : j ∈ I <;> simp [hj, hjI]
    have h₁ : finrank ℝ (rowSpan A (I ∪ support u)) ≤
        finrank ℝ (rowSpan A I) + ((support u \ I).erase i).card := by
      rw [← rowSpan_erase hu subset_union_right hi, he]
      exact finrank_union_le _ _
    have h₂ := card_erase_add_one hiS
    have h₃ : (I ∪ support u).card = I.card + (support u \ I).card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    omega

/-- Repeat the deletion until no short relation remains. -/
theorem retained_rows (A : Matrix (Fin m) (Fin n) ℝ) (s t : ℕ) (a : ℕ) :
    ∀ R : Finset (Fin m), t + a ≤ R.card →
      (¬ ∃ I ⊆ R, I.card ≤ a * s ∧ finrank ℝ (rowSpan A I) + a ≤ I.card) →
      ∃ K ⊆ R, t + 1 ≤ K.card ∧ rowSpan A K = rowSpan A R ∧ NoShort s A K := by
  induction a with
  | zero =>
    intro R _ h
    exact (h ⟨∅, empty_subset _, by simp, by
      rw [rowSpan, coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot, card_empty]⟩).elim
  | succ a ih =>
    intro R hR h
    by_cases hn : NoShort s A R
    · exact ⟨R, Subset.rfl, by omega, rfl, hn⟩
    · unfold NoShort at hn
      push Not at hn
      obtain ⟨u, hs, hu, hne, hc⟩ := hn
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have hiR : i ∈ R := hs (mem_support.mpr hi)
      obtain ⟨K, hK, hcard, hspan, hno⟩ := ih (R.erase i) (by rw [card_erase_of_mem hiR]; omega)
        (fun h' => h (delete_witness hs hu hc hi h'))
      exact ⟨K, hK.trans (erase_subset _ _), hcard, hspan.trans (rowSpan_erase hu hs hi), hno⟩

/-- More labels than the rank of their rows force a relation. -/
theorem exists_relation {K : Finset (Fin m)} (h : finrank ℝ (rowSpan A K) < K.card) :
    ∃ u : Fin m → ℝ, support u ⊆ K ∧ u ᵥ* A = 0 ∧ u ≠ 0 := by
  have hd : ¬ LinearIndependent ℝ (fun i : K => A.row i) := by
    intro hl
    have := finrank_span_eq_card hl
    rw [show Set.range (fun i : K => A.row i) = A.row '' (K : Set (Fin m)) by
      ext; simp, Fintype.card_coe] at this
    exact h.ne this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨fun j => if hj : j ∈ K then g ⟨j, hj⟩ else 0, ?_, ?_, ?_⟩
  · intro j hj
    by_contra hn
    exact mem_support.mp hj (by simp [hn])
  · ext l
    have hl : ∑ j : K, g j * A j l = 0 := by simpa [Finset.sum_apply] using congrFun hg l
    change ∑ j, (if hj : j ∈ K then g ⟨j, hj⟩ else 0) * A j l = 0
    refine (sum_subset (subset_univ K) fun j _ hj => ?_).symm.trans ?_
    · rw [dite_eq_right hj, zero_mul]
    · rw [← sum_coe_sort K]
      exact (sum_congr rfl fun j _ => by rw [dite_eq_left j.2]).trans hl
  · refine Function.ne_iff.mpr ⟨i, ?_⟩
    simpa using hi

/-- Choose a prescribed number of spanning labels inside a retained set. -/
theorem select {K : Finset (Fin m)} {l : ℕ} (hr : finrank ℝ (rowSpan A K) ≤ l) (hl : l ≤ K.card) :
    ∃ I ⊆ K, I.card = l ∧ rowSpan A I = rowSpan A K := by
  obtain ⟨κ, e, he, hspan, hlin⟩ := exists_linearIndependent' ℝ (fun i : K => A.row i)
  have : Finite κ := Finite.of_injective _ he
  let _ := Fintype.ofFinite κ
  have hrange : Set.range (fun i : K => A.row i) = A.row '' (K : Set (Fin m)) := by ext; simp
  let E := univ.image (fun k => (e k : Fin m))
  have hE : E ⊆ K := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact (e k).2
  have hsize : E.card ≤ l := by
    refine card_image_le.trans ?_
    rw [card_univ, ← finrank_span_eq_card hlin, hspan, hrange]
    exact hr
  obtain ⟨I, hEI, hIK, hI⟩ := exists_subsuperset_card_eq hE hsize hl
  refine ⟨I, hIK, hI, le_antisymm (rowSpan_mono hIK) ?_⟩
  refine le_trans ?_ (rowSpan_mono hEI)
  rw [rowSpan, ← hrange, ← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact row_mem (mem_image_of_mem _ (mem_univ k))

end FiniteMath.Verification.ExpansionRectLocal
end
