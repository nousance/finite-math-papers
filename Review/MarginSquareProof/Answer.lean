module

public import Review.MarginSquareProof.Kernel
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # The joined squares as binary tables -/

noncomputable section
namespace MarginSquare
open Finset
open scoped Classical

theorem square_family (s : ℕ) :
    ∃ X : Fin (14 * (7 * s + 1)) → Fin (14 * (7 * s + 1)) → Bool,
      ((∀ i, (#{j | X i j = true} : ℝ) = 3 / 7 * (14 * (7 * s + 1) : ℕ)) ∧
        ∀ j, (#{i | X i j = true} : ℝ) = 3 / 7 * (14 * (7 * s + 1) : ℕ)) ∧
      14 * (7 * s + 1) - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank = 1 ∧
        ∀ f g : Fin (14 * (7 * s + 1) - 2) → Fin (14 * (7 * s + 1)),
          Function.Injective f → Function.Injective g →
            ((Matrix.of fun i j => (if X i j then (1 : ℝ) else 0) - 3 / 7).submatrix f g).det ≠ 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N = 14 * (7 * s + 1) := ⟨_, rfl⟩
  let e : Fin N ≃ Fin (7 * s + 1) × Fin 14 :=
    (finCongr hN).trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
  rw [← hN]
  let X : Fin N → Fin N → Bool := fun i j => decide (square s (e i) (e j) = 1)
  have ent : ∀ i j, (if X i j then (1 : ℝ) else 0) = (square s (e i) (e j) : ℝ) := by
    intro i j
    rcases square_bits s (e i) (e j) with h | h <;> simp [X, h]
  have Nr : (N : ℝ) = 14 * (7 * s + 1) := by rw [hN]; push_cast; ring
  have row : ∀ i, ∑ j, (square s (e i) (e j) : ℝ) = 6 * (7 * s + 1) := fun i => by
    rw [e.sum_comp fun y => (square s (e i) y : ℝ)]; exact square_row s _
  have col : ∀ j, ∑ i, (square s (e i) (e j) : ℝ) = 6 * (7 * s + 1) := fun j => by
    rw [e.sum_comp fun x => (square s x (e j) : ℝ)]; exact square_col s _
  let y : Fin N → ℝ := fun j => long (e j)
  have yi : Function.Injective y := (long_injective _).comp e.injective
  have left : ∀ j, ∑ i, y i * (square s (e i) (e j) : ℝ) = 0 := fun j => by
    simp only [y]
    rw [e.sum_comp fun x => long x * (square s x (e j) : ℝ)]; exact square_left s _
  have right : ∀ i, ∑ j, (square s (e i) (e j) : ℝ) * y j = 0 := fun i => by
    simp only [y]
    rw [e.sum_comp fun x => (square s (e i) x : ℝ) * long x]; exact square_right s _
  have ker : ∀ z : Fin N → ℝ, (∀ i, ∑ j, (square s (e i) (e j) : ℝ) * z j = 0) → ∃ c, ∀ j, z j = c * y j := by
    intro z hz
    obtain ⟨c, hc⟩ := square_kernel s (fun x => z (e.symm x)) (by
      intro x
      have := hz (e.symm x)
      rw [← e.sum_comp fun y => (square s x y : ℝ) * z (e.symm y)]
      simpa using this)
    exact ⟨c, fun j => by simpa [y] using hc (e j)⟩
  have y0 : ∑ i, y i = 0 := by
    have h : ∑ j, ∑ i, y i * (square s (e i) (e j) : ℝ) = 0 := by simp [left]
    rw [sum_comm] at h
    simp only [← mul_sum, row, ← sum_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exfalso; have : (0 : ℝ) < 6 * (7 * s + 1) := by positivity
      linarith
  refine ⟨X, ⟨fun i => ?_, fun j => ?_⟩, ?_, ?_⟩
  · have := row i
    simp only [← ent] at this
    rw [card_filter]; push_cast; rw [this, Nr]; ring
  · have := col j
    simp only [← ent] at this
    rw [card_filter]; push_cast; rw [this, Nr]; ring
  · obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin N) (Fin N) ℝ, A = Matrix.of fun i j => if X i j then (1 : ℝ) else 0 := ⟨_, rfl⟩
    rw [← hA]
    have mv : ∀ z i, A.mulVec z i = ∑ j, (square s (e i) (e j) : ℝ) * z j := by
      intro z i
      rw [hA]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ent]
    have k : LinearMap.ker A.mulVecLin = Submodule.span ℝ {y} := by
      ext z
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hz
        obtain ⟨c, hc⟩ := ker z fun i => by rw [← mv]; exact congrFun hz i
        exact ⟨c, funext fun j => (hc j).symm⟩
      · rintro ⟨c, rfl⟩
        rw [map_smul]
        have : A.mulVecLin y = 0 := funext fun i => (mv y i).trans (right i)
        rw [this, smul_zero]
    have yne : y ≠ 0 := by
      intro h
      have h1 := congrFun h (e.symm (0, 0))
      have h2 : long ((0 : Fin (7 * s + 1)), (0 : Fin 14)) = 0 := by simpa [y] using h1
      unfold long null at h2
      norm_num at h2
    have r := A.mulVecLin.finrank_range_add_finrank_ker
    rw [k, finrank_span_singleton yne, Module.finrank_fin_fun] at r
    have : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := (Matrix.finrank_range_mulVecLin A).symm
    omega
  · intro f g hf hg
    have := minors (N := N) (by omega) (Matrix.of fun i j => (square s (e i) (e j) : ℝ)) (a := 6 * (7 * s + 1))
      (p := 3 / 7) (by rw [Nr]; ring) row col y y ker left y0 yi yi f g hf hg
    simp only [ent]
    exact this

end MarginSquare
