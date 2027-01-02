module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.Seminorm

@[expose] public section

/-! # Half nets of a unit ball -/

set_option autoImplicit false

noncomputable section
namespace DiagonalSingular
open Finset Module

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A maximal set of points of the unit ball at mutual distance at least 1/2. -/
lemma net : ∃ N : Finset E, #N ≤ 5 ^ finrank ℝ E ∧ (∀ x ∈ N, ‖x‖ ≤ 1) ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ < 1 / 2 := by
  classical
  let good : Finset E → Prop := fun N => (∀ x ∈ N, ‖x‖ ≤ 1) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → 1 / 2 ≤ ‖x - y‖
  have bound : ∀ N, good N → #N ≤ 5 ^ finrank ℝ E := by
    intro N hN
    have inj : Function.Injective fun x : E => (2 : ℝ) • x := smul_right_injective E two_ne_zero
    rw [← card_image_of_injective N inj]
    apply Besicovitch.card_le_of_separated
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
      rw [norm_smul]; have := hN.1 x hx; norm_num; linarith
    · intro c hc d hd cd
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hd
      have := hN.2 x hx y hy fun e => cd (by rw [e])
      rw [← smul_sub, norm_smul]; norm_num; linarith
  obtain ⟨N, hN, mx⟩ : ∃ N, good N ∧ ∀ N', good N' → #N' ≤ #N := by
    have ex : ∃ k, ∃ N, good N ∧ #N = k := ⟨0, ∅, by simp [good], rfl⟩
    have h := Nat.findGreatest_spec (P := fun k => ∃ N, good N ∧ #N = k) (n := 5 ^ finrank ℝ E) (Nat.zero_le _) (by exact ⟨∅, by simp [good], rfl⟩)
    obtain ⟨N, hN, e⟩ := h
    refine ⟨N, hN, fun N' hN' => ?_⟩
    rw [e]
    exact Nat.le_findGreatest (bound N' hN') ⟨N', hN', rfl⟩
  refine ⟨N, bound N hN, hN.1, fun x hx => ?_⟩
  by_contra c
  push Not at c
  have xN : x ∉ N := fun h => by have := c x h; simp at this; norm_num at this
  have := mx (insert x N) ⟨fun y hy => ?_, fun y hy z hz yz => ?_⟩
  · rw [card_insert_of_notMem xN] at this; omega
  · rcases mem_insert.1 hy with rfl | h
    · exact hx
    · exact hN.1 y h
  · rcases mem_insert.1 hy with rfl | h <;> rcases mem_insert.1 hz with rfl | h'
    · exact absurd rfl yz
    · exact c z h'
    · rw [← norm_neg, neg_sub]; exact c y h
    · exact hN.2 y h z h' yz

variable {E}

/-- A linear form that is at most M on the net is at most 2M on the ball. -/
lemma extend {N : Finset E} (h : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ < 1 / 2) (f : E →ₗ[ℝ] ℝ) {M : ℝ}
    (hM : ∀ y ∈ N, |f y| ≤ M) : ∀ x : E, ‖x‖ ≤ 1 → |f x| ≤ 2 * M := by
  let F : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have M0 : 0 ≤ M := by
    obtain ⟨y, hy, -⟩ := h 0 (by simp)
    exact (abs_nonneg _).trans (hM y hy)
  have le : ‖F‖ ≤ 2 * M := by
    have : ‖F‖ ≤ M + ‖F‖ / 2 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro x hx
      obtain ⟨y, hy, d⟩ := h x hx.le
      have h1 : F x = F y + F (x - y) := by rw [← map_add]; congr 1; abel
      have h2 := F.le_opNorm (x - y)
      have h3 : ‖F y‖ ≤ M := hM y hy
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      nlinarith [norm_nonneg F]
    linarith
  intro x hx
  have h2 := F.le_opNorm x
  have : |f x| = ‖F x‖ := rfl
  rw [this]
  nlinarith [norm_nonneg F]

end DiagonalSingular
