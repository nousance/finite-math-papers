module

public import Review.NearFair.NearSparse.Main

@[expose] public section

/-! # Statement fidelity and the coefficient trichotomy -/

namespace NearFair.NearSparse

open Tikhomirov Finset Compressible

noncomputable section

/-- Literal distance-to-a-two-sparse-vector version of the event in the note. -/
def NearTwoSparseDistance {m n : ℕ} (κ : ℝ) (W : Fin m → Fin n → Bool) : Prop :=
  ∃ y : Fin m → ℝ, l2norm y = 1 ∧ signAction (fun j i => W i j) y = 0 ∧
    ∃ z : Fin m → ℝ, suppCard z ≤ 2 ∧ l2norm (y - z) ≤ κ

theorem nearTwoSparseDistance_iff {m n : ℕ} (κ : ℝ) (W : Fin m → Fin n → Bool) :
    NearTwoSparseDistance κ W ↔ NearlyTwoSparseKernel κ W := by
  constructor
  · rintro ⟨y, hy, hker, z, hz, hyz⟩
    let S : Finset (Fin m) := univ.filter fun i => z i ≠ 0
    refine ⟨y, hy, hker, S, hz, ?_⟩
    have he : restrictTo Sᶜ y = restrictTo Sᶜ (y - z) := by
      funext i
      by_cases hi : i ∈ Sᶜ
      · have hz0 : z i = 0 := by
          have hnot := mem_compl.mp hi
          simpa only [S, mem_filter, mem_univ, true_and, not_not] using hnot
        simp only [restrictTo, ite_eq_left hi, Pi.sub_apply, hz0, sub_zero]
      · simp only [restrictTo, ite_eq_right hi]
    rw [he]
    exact (l2norm_restrict_le Sᶜ (y - z)).trans hyz
  · rintro ⟨y, hy, hker, S, hS, ht⟩
    refine ⟨y, hy, hker, restrictTo S y, ?_, ?_⟩
    · have hs : (univ.filter fun i => restrictTo S y i ≠ 0) ⊆ S := by
        intro i hi
        by_contra hnot
        have h := (mem_filter.mp hi).2
        exact h (by simp [restrictTo, hnot])
      exact (card_le_card hs).trans hS
    · have he : y - restrictTo S y = restrictTo Sᶜ y := by
        funext i
        by_cases hi : i ∈ S <;> simp [restrictTo, hi]
      rwa [he]

/-- Every coefficient vector is in class I, class II, or has a tail of norm
at most `κ` outside at most two coordinates. No unit-norm assumption is needed. -/
theorem class_or_sparse_tail {n : ℕ} (K κ ν : ℝ) (y : Fin n → ℝ) :
    ClassI K ν y ∨ ClassII K κ ν y ∨
      ∃ S : Finset (Fin n), S.card ≤ 2 ∧ l2norm (restrictTo Sᶜ y) ≤ κ := by
  by_cases hI : ClassI K ν y
  · exact Or.inl hI
  · have hc : (largeCoords K ν y).card ≤ 2 := by unfold ClassI at hI; omega
    by_cases hII : κ ≤ l2norm (restrictTo (largeCoords K ν y)ᶜ y)
    · exact Or.inr (Or.inl ⟨hc, hII⟩)
    · exact Or.inr (Or.inr ⟨largeCoords K ν y, hc, (lt_of_not_ge hII).le⟩)

theorem exists_near_sparse_distance_bound :
    ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
      ∀ m : ℕ, ∀ p K κ : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 → 64 ≤ K → κ ≤ 1 / (200 * K) →
        prob (bernMat p (Fin (m + 3)) (Fin (m + 4)))
          (fun W => Pairless W ∧ NearTwoSparseDistance κ W) ≤
        C * ((m : ℝ) + 4) ^ 2 * ((17 : ℝ) / 50) ^ (m + 4) := by
  obtain ⟨w, C, hw, hw200, hC, h⟩ := exists_near_sparse_bound
  refine ⟨w, C, hw, hw200, hC, ?_⟩
  intro m p K κ hp0 hp1 hK hκ
  have he : (fun W : Fin (m + 3) → Fin (m + 4) → Bool => Pairless W ∧ NearTwoSparseDistance κ W) =
      (fun W => Pairless W ∧ NearlyTwoSparseKernel κ W) := by
    funext W
    apply propext
    rw [nearTwoSparseDistance_iff]
  rw [he]
  exact h m p K κ hp0 hp1 hK hκ

end

end NearFair.NearSparse
