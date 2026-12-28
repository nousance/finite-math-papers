module

public import Review.SymmCountLevelsProof.Final

@[expose] public section

/-! # It is enough to have the catalogues for large `s` -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

theorem catalogue_trivial (s : ℕ) : CatalogueAt s 1 s 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ i => i.elim0, fun P hP => ⟨0, P, subset_rfl, hP, by simp, ?_, ?_⟩⟩
  · intro v _
    change _ ∈ LinearMap.ker _
    rw [LinearMap.mem_ker]
    ext i; exact i.elim0
  · refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fin_fun]; omega

theorem catalogues_of_large (c : ℝ) (s₀ : ℕ) (h : ∀ s : ℕ, s₀ ≤ s → ∃ (M e : ℕ) (a : ℝ),
    CatalogueAt s M e a ∧ 0 ≤ a ∧ (M:ℝ) ≤ (2:ℝ)^(c*((s:ℝ)^2*omega s)) ∧ (e:ℝ) ≤ c*(s*omega s) ∧
      a ≤ c*(s*omega s)) : Catalogues := by
  have T0 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s₀)
  have c1 : c ≤ max c (scaleT s₀) := le_max_left _ _
  have c2 : scaleT s₀ ≤ max c (scaleT s₀) := le_max_right _ _
  refine ⟨max c (scaleT s₀), by linarith, fun s hs => ?_⟩
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have ω0 : 0 ≤ omega s := Real.sqrt_nonneg _
  rcases lt_or_ge s s₀ with hlt | hge
  · refine ⟨1, s, 0, catalogue_trivial s, le_rfl, ?_, ?_, by positivity⟩
    · rw [Nat.cast_one]; exact Real.one_le_rpow one_le_two (by positivity)
    · have h1 := inv_le_omega s0
      have h2 := one_le_scaleT s0
      have h3 : scaleT s ≤ scaleT s₀ := by
        refine Real.logb_le_logb_of_le one_lt_two (by linarith) ?_
        have : (s:ℝ) ≤ s₀ := by exact_mod_cast hlt.le
        linarith
      rw [div_le_iff₀ (by linarith)] at h1
      calc (s:ℝ) = s*1 := (mul_one _).symm
        _ ≤ s*(omega s*scaleT s) := by gcongr
        _ ≤ s*(omega s*max c (scaleT s₀)) := by gcongr; linarith
        _ = _ := by ring
  · obtain ⟨M, e, a, h1, h2, h3, h4, h5⟩ := h s hge
    refine ⟨M, e, a, h1, h2, h3.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_), h4.trans ?_, h5.trans ?_⟩
    · gcongr
    · gcongr
    · gcongr

end FiniteMath.SymmCount
