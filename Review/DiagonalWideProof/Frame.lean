module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Tight frames

If Σ_e ⟨w_e, w_f⟩ w_e = κ w_f for all f, then Σ_e ⟨w_e, v⟩^2 = κ Σ_i ⟨o_i, v⟩^2 for an orthonormal basis o of the span, and κ dim = Σ |w_e|^2. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset
open scoped Classical InnerProductSpace

section abstract_frame
variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fintype E] {w : E → F} {κ : ℝ}

theorem frame_span (tight : ∀ f, ∑ e, ⟪w e, w f⟫_ℝ • w e = κ • w f) {u : F} (hu : u ∈ Submodule.span ℝ (Set.range w)) :
    ∑ e, ⟪w e, u⟫_ℝ • w e = κ • u := by
  induction hu using Submodule.span_induction with
  | mem u h => obtain ⟨f, rfl⟩ := h; exact tight f
  | zero => simp
  | add u v _ _ h1 h2 => simp only [inner_add_right, add_smul, sum_add_distrib, h1, h2, smul_add]
  | smul c u _ h => simp only [inner_smul_right, mul_smul, ← smul_sum, h]; rw [smul_comm]

theorem frame_eq (tight : ∀ f, ∑ e, ⟪w e, w f⟫_ℝ • w e = κ • w f) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Submodule.span ℝ (Set.range w))) (v : F) :
    ∑ e, ⟪w e, v⟫_ℝ ^ 2 = κ * ∑ i, ⟪(b i : F), v⟫_ℝ ^ 2 := by
  have h1 : ∀ i, ∑ e, ⟪w e, v⟫_ℝ * ⟪(b i : F), w e⟫_ℝ = κ * ⟪(b i : F), v⟫_ℝ := by
    intro i
    have := congrArg (fun z => ⟪z, v⟫_ℝ) (frame_span tight (b i).2)
    simp only [sum_inner, real_inner_smul_left] at this
    rw [← this]; exact sum_congr rfl fun e _ => by rw [real_inner_comm (w e) (b i : F)]; ring
  have h2 : ∀ e, w e = ∑ i, ⟪(b i : F), w e⟫_ℝ • (b i : F) := by
    intro e
    have := congrArg Subtype.val (b.sum_repr ⟨w e, Submodule.subset_span ⟨e, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner] at this
    exact this.symm
  calc ∑ e, ⟪w e, v⟫_ℝ ^ 2 = ∑ e, ⟪w e, v⟫_ℝ * ∑ i, ⟪(b i : F), w e⟫_ℝ * ⟪(b i : F), v⟫_ℝ := by
        refine sum_congr rfl fun e _ => ?_
        rw [pow_two]; congr 1
        conv_lhs => rw [h2 e]
        rw [sum_inner]; simp only [real_inner_smul_left]
    _ = ∑ i, (∑ e, ⟪w e, v⟫_ℝ * ⟪(b i : F), w e⟫_ℝ) * ⟪(b i : F), v⟫_ℝ := by
        simp only [mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring
    _ = _ := by
        simp only [h1, mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem frame_dim (tight : ∀ f, ∑ e, ⟪w e, w f⟫_ℝ • w e = κ • w f) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Submodule.span ℝ (Set.range w))) : ∑ e, ‖w e‖ ^ 2 = κ * Fintype.card ι := by
  have h1 : ∀ e, ‖w e‖ ^ 2 = ∑ i, ⟪w e, (b i : F)⟫_ℝ ^ 2 := by
    intro e
    have := b.sum_sq_norm_inner_right ⟨w e, Submodule.subset_span ⟨e, rfl⟩⟩
    rw [Submodule.coe_norm] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [Submodule.coe_inner, Real.norm_eq_abs, sq_abs, real_inner_comm]
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ i, ∑ e, ⟪w e, (b i : F)⟫_ℝ ^ 2 = κ := by
    intro i
    rw [frame_eq tight b]
    have : ∀ j, ⟪(b j : F), (b i : F)⟫_ℝ = if j = i then 1 else 0 := fun j => by
      rw [← Submodule.coe_inner]; exact orthonormal_iff_ite.mp b.orthonormal j i
    simp [this]
  simp only [h2, sum_const, card_univ, nsmul_eq_mul]; ring
end abstract_frame

end DiagonalWide
