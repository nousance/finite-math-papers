module

public import Review.NearFair.CorankTwoStructure

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic

noncomputable section

def HasRowPair {m n : ℕ} (A : Fin m → Fin n → Bool) : Prop :=
  ∃ i j : Fin m, i ≠ j ∧ ∃ s : Bool, SignedCopy A i j s

/-- The rectangular remainder appearing after one elementary row deletion.
Only the row side is required to be pairless. -/
def RowPairlessDefect (d : ℕ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect A).rank + d ≤ m ∧ NoProportionalRows (signMatrixRect A)

def RowPairReduction {m n : ℕ} (A : Fin (m + 1) → Fin n → Bool) : Prop :=
  ∃ k : Fin (m + 1), ∃ i : Fin m, ∃ s : Bool,
    SignedCopy A (k.succAbove i) k s ∧ RowPairlessDefect 1 (dropRow k A)

theorem hasRowPair_iff_not_pairless {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n → Bool) :
    HasRowPair A ↔ ¬NoProportionalRows (signMatrixRect A) := by
  classical
  constructor
  · rintro ⟨i, j, hij, s, hs⟩ h
    exact (noProportionalRows_iff_no_copy hn A).mp h i j hij s hs
  · intro h
    by_contra hnPair
    apply h
    apply (noProportionalRows_iff_no_copy hn A).mpr
    intro i j hij s hs
    exact hnPair ⟨i, j, hij, s, hs⟩

/-- The retained matrix is genuinely row dependent and pairless, and its
rank equals the original rank. -/
theorem rowPairReduction_of_unstructured {m n : ℕ} (hn : 0 < n)
    (A : Fin (m + 1) → Fin n → Bool) (hrank : (signMatrixRect A).rank + 2 ≤ m + 1)
    (hpair : HasRowPair A)
    (hstructured : ¬∃ l : Copy2Label (m + 1), columnEvent (copy2Pattern l) A) :
    RowPairReduction A := by
  obtain ⟨i, j, hij, s, hcopy⟩ := hpair
  obtain ⟨i', hi'⟩ := (finSuccAboveEquiv j).surjective ⟨i, hij⟩
  have he : j.succAbove i' = i := congrArg Subtype.val hi'
  refine ⟨j, i', s, ?_, ?_⟩
  · simpa only [he] using hcopy
  · refine ⟨?_, drop_copy_pairless hn A i j hij s hcopy hstructured⟩
    rw [drop_copy_rank_eq A i j hij s hcopy]
    omega

theorem no_row_labels_of_unstructured {n : ℕ} (A : Fin n → Fin n → Bool)
    (h : ¬copy2StructuredEvent n A) :
    ¬∃ l : Copy2Label n, columnEvent (copy2Pattern l) A := by
  rintro ⟨l, hl⟩
  exact h ⟨(false, l), hl⟩

theorem no_col_labels_of_unstructured {n : ℕ} (A : Fin n → Fin n → Bool)
    (h : ¬copy2StructuredEvent n A) :
    ¬∃ l : Copy2Label n, columnEvent (copy2Pattern l) (fun i j => A j i) := by
  rintro ⟨l, hl⟩
  exact h ⟨(true, l), hl⟩

/-- Complete deterministic case cover for corank two outside the actual
structured union. No probabilistic remainder is an assumption. -/
theorem corankTwo_unstructured_cover {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Bool)
    (hrank : (signMatrixRect A).rank + 2 ≤ m + 1)
    (hstructured : ¬copy2StructuredEvent (m + 1) A) :
    PairlessRankDefect 2 A ∨ RowPairReduction A ∨ RowPairReduction (fun i j => A j i) := by
  classical
  by_cases hrows : NoProportionalRows (signMatrixRect A)
  · by_cases hcols : NoProportionalCols (signMatrixRect A)
    · exact Or.inl ⟨hrank, hrows, hcols⟩
    · apply Or.inr ∘ Or.inr
      apply rowPairReduction_of_unstructured (by omega : 0 < m + 1) (fun i j => A j i)
      · change (signMatrixRect A).transpose.rank + 2 ≤ m + 1
        simpa only [rank_transpose] using hrank
      · exact (hasRowPair_iff_not_pairless (by omega) (fun i j => A j i)).mpr hcols
      · exact no_col_labels_of_unstructured A hstructured
  · apply Or.inr ∘ Or.inl
    exact rowPairReduction_of_unstructured (by omega) A hrank
      ((hasRowPair_iff_not_pairless (by omega) A).mpr hrows)
      (no_row_labels_of_unstructured A hstructured)

theorem corankTwo_cover {m : ℕ} (A : Fin (m + 1) → Fin (m + 1) → Bool)
    (hrank : (signMatrixRect A).rank + 2 ≤ m + 1) :
    copy2StructuredEvent (m + 1) A ∨ PairlessRankDefect 2 A ∨
      RowPairReduction A ∨ RowPairReduction (fun i j => A j i) := by
  classical
  by_cases hs : copy2StructuredEvent (m + 1) A
  · exact Or.inl hs
  · exact Or.inr (corankTwo_unstructured_cover A hrank hs)

end

end NearFair
