module

public import Review.NearFair.SecondReduction
public import Review.NearFair.CircuitPairUnions
public import Review.NearFair.ThirdDefinitions
public import Review.NearFair.Analytic.ThetaExclusion

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def ThirdRectangularEvent {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  RankDefectWith 1 (NoShortRows {4, 6}) W

def FourFourOffTheta {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  (NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W) ∧ HasCircuitPair 4 4 W

def FourSixPairless {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  NoProportionalRows (signMatrixRect W) ∧ HasCircuitPair 4 6 W

def SixSixNoFour {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  (NoProportionalRows (signMatrixRect W) ∧ ¬HasBalancedCircuit 4 W) ∧ HasCircuitPair 6 6 W

def ThirdRowObstruction {m n : ℕ} (W : Fin (m + 1) → Fin n → Bool) : Prop :=
  FourFourOffTheta W ∨ FourSixPairless W ∨ SixSixNoFour W ∨
    CircuitReduction 3 ThirdRectangularEvent W ∨ CircuitReduction 5 ThirdRectangularEvent W

theorem circuit_drop_support_ne_general {r s m : ℕ}
    (e : Fin (r + 1) ↪ Fin (m + 1)) (b : Fin s ↪ Fin m) :
    selectedSet e ≠ selectedSet
      (b.trans ⟨(e 0).succAbove, Fin.succAbove_right_injective⟩) := by
  intro he
  have hm := mem_selectedSet e 0
  rw [he] at hm
  obtain ⟨i, _, hi⟩ := mem_map.mp hm
  exact Fin.succAbove_ne (e 0) (b i) hi

theorem four_circuit_third_delete_cover {m n : ℕ}
    (W : Fin (m + 1) → Fin n → Bool)
    (hrank : (signMatrixRect W).rank + 2 ≤ m + 1)
    (hpairless : NoProportionalRows (signMatrixRect W))
    (htheta : NoThetaRows W) (hcircuit : HasBalancedCircuit 4 W) :
    ThirdRowObstruction W := by
  obtain ⟨e, σ, he⟩ := hcircuit
  by_cases h4 : HasBalancedCircuit 4 (dropRow (e 0) W)
  · obtain ⟨b, τ, hb⟩ := h4
    exact Or.inl ⟨⟨hpairless, htheta⟩, e,
      b.trans ⟨(e 0).succAbove, Fin.succAbove_right_injective⟩, σ, τ,
      circuit_drop_support_ne_general e b, he, hb⟩
  · by_cases h6 : HasBalancedCircuit 6 (dropRow (e 0) W)
    · obtain ⟨b, τ, hb⟩ := h6
      exact Or.inr (Or.inl ⟨hpairless, e,
        b.trans ⟨(e 0).succAbove, Fin.succAbove_right_injective⟩, σ, τ,
        circuit_drop_support_ne_general e b, he, hb⟩)
    · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
      refine ⟨e, σ, ⟨?_, noProportionalRows_dropRow hpairless (e 0), ?_⟩, he⟩
      · rw [balancedCircuit_drop_rank e σ W he]
        omega
      · intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact h4
        · exact h6

theorem six_circuit_third_delete_cover {m n : ℕ}
    (W : Fin (m + 1) → Fin n → Bool)
    (hrank : (signMatrixRect W).rank + 2 ≤ m + 1)
    (hpairless : NoProportionalRows (signMatrixRect W))
    (h4 : ¬HasBalancedCircuit 4 W) (hcircuit : HasBalancedCircuit 6 W) :
    ThirdRowObstruction W := by
  obtain ⟨e, σ, he⟩ := hcircuit
  by_cases h6 : HasBalancedCircuit 6 (dropRow (e 0) W)
  · obtain ⟨b, τ, hb⟩ := h6
    exact Or.inr (Or.inr (Or.inl ⟨⟨hpairless, h4⟩, e,
      b.trans ⟨(e 0).succAbove, Fin.succAbove_right_injective⟩, σ, τ,
      circuit_drop_support_ne_general e b, he, hb⟩))
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    refine ⟨e, σ, ⟨?_, noProportionalRows_dropRow hpairless (e 0), ?_⟩, he⟩
    · rw [balancedCircuit_drop_rank e σ W he]
      omega
    · intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact noBalancedCircuit_row_restriction
          ⟨(e 0).succAbove, Fin.succAbove_right_injective⟩ W h4
      · exact h6

theorem pairless_third_cover {m : ℕ}
    (W : Fin (m + 1) → Fin (m + 1) → Bool) (hW : PairlessRankDefect 2 W)
    (hθ : NoThetaRows W) (hθT : NoThetaRows (fun j i => W i j)) :
    CircuitFreeRankDefect 2 {4, 6} W ∨
      ThirdRowObstruction W ∨ ThirdRowObstruction (fun j i => W i j) := by
  by_cases hr4 : HasBalancedCircuit 4 W
  · exact Or.inr (Or.inl (four_circuit_third_delete_cover W hW.1 hW.2.1 hθ hr4))
  by_cases hr6 : HasBalancedCircuit 6 W
  · exact Or.inr (Or.inl (six_circuit_third_delete_cover W hW.1 hW.2.1 hr4 hr6))
  have hrankT : (signMatrixRect (fun j i => W i j)).rank + 2 ≤ m + 1 := by
    change (signMatrixRect W).transpose.rank + 2 ≤ m + 1
    simpa only [rank_transpose] using hW.1
  by_cases hc4 : HasBalancedCircuit 4 (fun j i => W i j)
  · exact Or.inr (Or.inr (four_circuit_third_delete_cover _ hrankT hW.2.2 hθT hc4))
  by_cases hc6 : HasBalancedCircuit 6 (fun j i => W i j)
  · exact Or.inr (Or.inr (six_circuit_third_delete_cover _ hrankT hW.2.2 hc4 hc6))
  refine Or.inl ⟨hW.1, ⟨hW.2.1, ?_⟩, ⟨hW.2.2, ?_⟩⟩
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hr4
    · exact hr6
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hc4
    · exact hc6

theorem third_unstructured_cover {m : ℕ}
    (W : Fin (m + 1) → Fin (m + 1) → Bool)
    (hrank : (signMatrixRect W).rank + 2 ≤ m + 1)
    (hstructured : ¬thirdStructuredEvent (m + 1) W) :
    CircuitFreeRankDefect 2 {4, 6} W ∨ ThirdRowObstruction W ∨
      ThirdRowObstruction (fun j i => W i j) ∨ PairReduction ThirdRectangularEvent W ∨
      PairReduction ThirdRectangularEvent (fun j i => W i j) := by
  have hno := mt (thirdStructuredEvent_iff W).mpr hstructured
  have hS : ¬secondStructuredEvent (m + 1) W := fun h => hno (Or.inl h)
  have hnoS := mt (secondStructuredEvent_iff W).mpr hS
  have hF : ¬copy2StructuredEvent (m + 1) W := fun h => hnoS (Or.inl h)
  have hθ : NoThetaRows W := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hθT : NoThetaRows (fun j i => W i j) :=
    fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hK : ∀ k ∈ ({4, 6} : Finset ℕ), 0 < k := by simp
  have hs : ∀ r : ℕ, r + 1 ∈ ({4, 6} : Finset ℕ) → ¬HasCopyCircuit r W := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with hr | hr
    · have he : r = 3 := by omega
      subst r
      exact fun h => hnoS (Or.inr (Or.inl h))
    · have he : r = 5 := by omega
      subst r
      exact fun h => hno (Or.inr (Or.inl h))
  have hsT : ∀ r : ℕ, r + 1 ∈ ({4, 6} : Finset ℕ) →
      ¬HasCopyCircuit r (fun j i => W i j) := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with hr | hr
    · have he : r = 3 := by omega
      subst r
      exact fun h => hnoS (Or.inr (Or.inr h))
    · have he : r = 5 := by omega
      subst r
      exact fun h => hno (Or.inr (Or.inr (Or.inl h)))
  by_cases hrows : NoProportionalRows (signMatrixRect W)
  · by_cases hcols : NoProportionalCols (signMatrixRect W)
    · rcases pairless_third_cover W ⟨hrank, hrows, hcols⟩ hθ hθT with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
      apply pairReduction_of_unstructured (by omega) {4, 6} hK (fun j i => W i j) _
        ((hasRowPair_iff_not_pairless (by omega) _).mpr hcols)
        (no_col_labels_of_unstructured W hF) hsT
      change (signMatrixRect W).transpose.rank + 2 ≤ m + 1
      simpa only [rank_transpose] using hrank
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    exact pairReduction_of_unstructured (by omega) {4, 6} hK W hrank
      ((hasRowPair_iff_not_pairless (by omega) _).mpr hrows)
      (no_row_labels_of_unstructured W hF) hs

end
end NearFair
