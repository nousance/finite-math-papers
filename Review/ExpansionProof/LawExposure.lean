module

public import Review.ExpansionProof.LawBridge

@[expose] public section

/-!
# Projected atom estimates with arbitrary output dimension

For a tall exposed matrix, only the exceptional event is enlarged by
restriction of its output. The selection in the subsequent test is allowed
to use all exposed entries.
-/

noncomputable section
namespace FiniteMath.Boundary

open FiniteMath.Review

variable {m l k j : ℕ} {ρ δ α ν η : ℝ}

/-- The coordinate projection used on the output of the exposed block. -/
def projectOutput (s : Fin k → Fin l) :
    EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 (fun i => v (s i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bad_projectOutput (s : Fin k → Fin l) (V : Submodule ℝ (EuclideanSpace ℝ (Fin l)))
    (x : Sample m l)
    (h : ExpansionProjection.bad ρ δ α ν η V (optBlock l m (transpose x))) :
    ExpansionProjection.bad ρ δ α ν η (V.map (projectOutput s))
      (optBlock k m (transpose (subSample id s x))) := by
  obtain ⟨u, hu, hV, ha⟩ := h
  exact ⟨u, hu, ⟨_, hV, rfl⟩, ha⟩

/-- A bound on all fresh row atoms for prescribed targets, including the
case of more output coordinates than inputs. The original array is written
with columns as samples, so its transpose is the exposed block. -/
theorem two_projected_atoms (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ j k : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ m l : ℕ, N ≤ m → m - l ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1 / 2 → m * δ ^ 2 ≤ T →
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin l)), Module.finrank ℝ V ≤ k →
          prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l =>
            ExpansionProjection.bad ρ δ α ν η V (optBlock l m (transpose x))) ≤ ξ ^ m := by
  obtain ⟨w, hw, hw', h⟩ := ExpansionProjection.projected_atoms hα hα' hν hν' hη
  refine ⟨w, hw, hw', ?_⟩
  intro T hT j k ξ hξ
  obtain ⟨N, hN, h'⟩ := h T hT j k ξ hξ
  refine ⟨N, hN, ?_⟩
  intro m l hm hj ρ δ hρ hρ' hδ hd V hV
  by_cases hl : l ≤ m
  · rw [prob_transpose (fun y => ExpansionProjection.bad ρ δ α ν η V (optBlock l m y)),
      prob_optBlock]
    exact h' m l hm hl hj ρ δ hρ hρ' hδ hd V hV
  have hρ₁ : ρ ≤ 1 := by linarith
  let s := Fin.castLE (le_of_not_ge hl)
  let W := V.map (projectOutput s)
  have hW : Module.finrank ℝ W ≤ k := (Submodule.finrank_map_le _ _).trans hV
  let P := fun y : Sample m m => ExpansionProjection.bad ρ δ α ν η W (optBlock m m y)
  refine (prob_mono hρ (pos_nonneg hρ₁ hδ) (neg_nonneg hρ₁ hδ)
    (F := fun x => P (transpose (subSample id s x))) (bad_projectOutput s V)).trans ?_
  rw [prob_subSample (pos_neg_sum _ _) Function.injective_id (Fin.castLE_injective _)
    (fun y => P (transpose y)), prob_transpose]
  unfold P
  rw [prob_optBlock]
  exact h' m m hm le_rfl (by omega) ρ δ hρ hρ' hδ hd W hW

end FiniteMath.Boundary
end
