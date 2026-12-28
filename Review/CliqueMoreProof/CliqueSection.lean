module

public import Review.CliqueMoreProof.CliqueExampleDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
/-!
# The section of the cube given by a graph
-/
noncomputable section
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueExamples
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The input with ones on S. -/
def indicator (S : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ S then 1 else 0

lemma outputs_inj : Function.Injective (outputs G) := fun x y h => by
  ext i
  exact congrFun h (.inl i)

lemma binary_iff (x : Fin n → ℝ) : (∀ i, outputs G x i = 0 ∨ outputs G x i = 1) ↔
    ∃ S : Finset (Fin n), G.IsClique (S : Set (Fin n)) ∧ x = indicator S := by
  constructor
  · intro h
    have hx (i : Fin n) : x i = 0 ∨ x i = 1 := h (.inl i)
    refine ⟨univ.filter fun i => x i = 1, ?_, ?_⟩
    · have main : ∀ i j : Fin n, i < j → x i = 1 → x j = 1 → G.Adj i j := by
        intro i j hij hi hj
        by_contra hn
        have := h (.inr ⟨(i, j), hij, hn⟩)
        change x i + x j = 0 ∨ x i + x j = 1 at this
        rw [hi, hj] at this
        norm_num at this
      intro i hi j hj hne
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact main i j hl hi hj
      · exact (main j i hl hj hi).symm
    · ext i
      rcases hx i with hi | hi <;> simp [indicator, hi]
  · rintro ⟨S, hS, rfl⟩ (i | p)
    · change indicator S i = 0 ∨ indicator S i = 1
      unfold indicator; split_ifs <;> simp
    · change indicator S p.1.1 + indicator S p.1.2 = 0 ∨ indicator S p.1.1 + indicator S p.1.2 = 1
      unfold indicator
      split_ifs with h1 h2 h2
      · exact absurd (hS h1 h2 p.2.1.ne) p.2.2
      · simp
      · simp
      · simp

theorem section_rank : Module.finrank ℝ (LinearMap.range (outputs G)) = n := by
  rw [LinearMap.finrank_range_of_inj (outputs_inj G)]; simp

lemma indicator_inj : Function.Injective (indicator : Finset (Fin n) → Fin n → ℝ) := by
  intro S T h
  ext i
  have := congrFun h i
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all [indicator]

theorem section_points : points (LinearMap.range (outputs G)) = cliqueCount G := by
  have e : {x | x ∈ LinearMap.range (outputs G) ∧ ∀ i, x i = 0 ∨ x i = 1} =
      (fun S => outputs G (indicator S)) '' ((univ.filter fun S : Finset (Fin n) =>
        G.IsClique (S : Set (Fin n)) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    ext z
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩
      obtain ⟨S, hS, rfl⟩ := (binary_iff G x).mp h
      exact ⟨S, by simpa using hS, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨_, rfl⟩, (binary_iff G _).mpr ⟨S, by simpa using hS, rfl⟩⟩
  rw [points, e]
  exact (Set.ncard_image_of_injective _ ((outputs_inj G).comp indicator_inj)).trans
    ((Set.ncard_coe_finset _).trans (by unfold cliqueCount; congr))

/-- The same subspace with numbered coordinates. -/
theorem numbered {N : ℕ} (h : n + Fintype.card (Missing G) = N) :
    ∃ W : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ W = n ∧ points W = cliqueCount G := by
  have hc : Fintype.card (Fin n ⊕ Missing G) = N := by rw [Fintype.card_sum, Fintype.card_fin, h]
  let e : (Fin n ⊕ Missing G) ≃ Fin N := Fintype.equivFinOfCardEq hc
  let f : (Fin n ⊕ Missing G → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have fx (x : Fin n ⊕ Missing G → ℝ) (i : Fin N) : f x i = x (e.symm i) := rfl
  refine ⟨(LinearMap.range (outputs G)).map f.toLinearMap, ?_, ?_⟩
  · exact (LinearEquiv.finrank_map_eq f _).trans (section_rank G)
  · rw [← section_points G, points, points, ← Set.ncard_image_of_injective _ f.injective]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      refine ⟨x, ⟨hx, fun i => ?_⟩, rfl⟩
      have := h (e i)
      change x (e.symm (e i)) = 0 ∨ x (e.symm (e i)) = 1 at this
      rwa [e.symm_apply_apply] at this
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun i => h (e.symm i)⟩

end CliqueMore
