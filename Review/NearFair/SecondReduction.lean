module

public import Review.NearFair.Analytic.CircuitPairUnion
public import Review.NearFair.CircuitDeletion
public import Review.NearFair.PairReduction
public import Review.NearFair.ExclusionSquare
public import Review.NearFair.SecondUnion

@[expose] public section

/-! # Actual deterministic covers for the second-scale square remainder -/

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

def SecondRectangularEvent {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  RankDefectWith 1 (NoShortRows {4}) W

def TwoFourPairless {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  NoProportionalRows (signMatrixRect W) ∧ HasTwoFourCircuits W

theorem circuit_drop_support_ne {m : ℕ} (e : Fin 4 ↪ Fin (m + 1))
    (b : Fin 4 ↪ Fin m) :
    selectedSet e ≠ selectedSet
      (b.trans ⟨(e 0).succAbove, Fin.succAbove_right_injective⟩) := by
  intro he
  have hm := mem_selectedSet e 0
  rw [he] at hm
  obtain ⟨i, _, hi⟩ := mem_map.mp hm
  exact Fin.succAbove_ne (e 0) (b i) hi

theorem pairless_circuit_delete_cover {m n : ℕ}
    (W : Fin (m + 1) → Fin n → Bool)
    (hrank : (signMatrixRect W).rank + 2 ≤ m + 1)
    (hpairless : NoProportionalRows (signMatrixRect W)) (hcircuit : HasBalancedCircuit 4 W) :
    TwoFourPairless W ∨ CircuitReduction 3 SecondRectangularEvent W := by
  classical
  obtain ⟨e, σ, he⟩ := hcircuit
  by_cases hc : HasBalancedCircuit 4 (dropRow (e 0) W)
  · obtain ⟨b, τ, hb⟩ := hc
    exact Or.inl ⟨hpairless, e,
      b.trans ⟨(e 0).succAbove, Fin.succAbove_right_injective⟩, σ, τ,
      circuit_drop_support_ne e b, he, hb⟩
  · apply Or.inr
    refine ⟨e, σ, ⟨?_, noProportionalRows_dropRow hpairless (e 0), ?_⟩, he⟩
    · rw [balancedCircuit_drop_rank e σ W he]
      omega
    · simpa only [Finset.mem_singleton, forall_eq] using hc

theorem pairless_second_cover {m : ℕ}
    (W : Fin (m + 1) → Fin (m + 1) → Bool) (hW : PairlessRankDefect 2 W) :
    CircuitFreeRankDefect 2 {4} W ∨
      (TwoFourPairless W ∨ CircuitReduction 3 SecondRectangularEvent W) ∨
      (TwoFourPairless (fun j i => W i j) ∨
        CircuitReduction 3 SecondRectangularEvent (fun j i => W i j)) := by
  classical
  by_cases hr : HasBalancedCircuit 4 W
  · exact Or.inr (Or.inl (pairless_circuit_delete_cover W hW.1 hW.2.1 hr))
  · by_cases hc : HasBalancedCircuit 4 (fun j i => W i j)
    · apply Or.inr ∘ Or.inr
      apply pairless_circuit_delete_cover (fun j i => W i j) _ hW.2.2 hc
      change (signMatrixRect W).transpose.rank + 2 ≤ m + 1
      simpa only [rank_transpose] using hW.1
    · refine Or.inl ⟨hW.1, ⟨hW.2.1, ?_⟩, ⟨hW.2.2, ?_⟩⟩
      · simpa only [Finset.mem_singleton, forall_eq] using hr
      · simpa only [Finset.mem_singleton, forall_eq] using hc

theorem second_unstructured_cover {m : ℕ}
    (W : Fin (m + 1) → Fin (m + 1) → Bool)
    (hrank : (signMatrixRect W).rank + 2 ≤ m + 1)
    (hstructured : ¬secondStructuredEvent (m + 1) W) :
    PairlessRankDefect 2 W ∨ PairReduction SecondRectangularEvent W ∨
      PairReduction SecondRectangularEvent (fun j i => W i j) := by
  classical
  have hno := mt (secondStructuredEvent_iff W).mpr hstructured
  have hF : ¬copy2StructuredEvent (m + 1) W := fun h => hno (Or.inl h)
  have hS : ¬HasCopyCircuit 3 W := fun h => hno (Or.inr (Or.inl h))
  have hST : ¬HasCopyCircuit 3 (fun j i => W i j) := fun h => hno (Or.inr (Or.inr h))
  have hK : ∀ k ∈ ({4} : Finset ℕ), 0 < k := by simp
  have hs : ∀ r : ℕ, r + 1 ∈ ({4} : Finset ℕ) → ¬HasCopyCircuit r W := by
    intro r hr
    have he : r = 3 := by simp only [mem_singleton] at hr; omega
    simpa only [he] using hS
  have hsT : ∀ r : ℕ, r + 1 ∈ ({4} : Finset ℕ) → ¬HasCopyCircuit r (fun j i => W i j) := by
    intro r hr
    have he : r = 3 := by simp only [mem_singleton] at hr; omega
    simpa only [he] using hST
  by_cases hrows : NoProportionalRows (signMatrixRect W)
  · by_cases hcols : NoProportionalCols (signMatrixRect W)
    · exact Or.inl ⟨hrank, hrows, hcols⟩
    · apply Or.inr ∘ Or.inr
      apply pairReduction_of_unstructured (by omega) {4} hK (fun j i => W i j) _
        ((hasRowPair_iff_not_pairless (by omega) _).mpr hcols)
        (no_col_labels_of_unstructured W hF) hsT
      change (signMatrixRect W).transpose.rank + 2 ≤ m + 1
      simpa only [rank_transpose] using hrank
  · apply Or.inr ∘ Or.inl
    exact pairReduction_of_unstructured (by omega) {4} hK W hrank
      ((hasRowPair_iff_not_pairless (by omega) _).mpr hrows)
      (no_row_labels_of_unstructured W hF) hs

end
end NearFair
