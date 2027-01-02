module

public import Review.SymmTypesProof.Core
public import Review.SymmGridProof.Pivot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Parity of alternating ranks, and low rank inside groups -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

theorem alternating_even {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : Aᵀ = (-1:ℂ) • A) : Even A.rank := by
  obtain ⟨I, h1, h2, -⟩ := SymmGrid.principal_sign A (-1) h
  set P := A.submatrix (fun i : I => i.1) (fun i : I => i.1)
  have t : Pᵀ = -P := by
    ext i j
    have := congrFun (congrFun h i.1) j.1
    simpa [P] using this
  have d : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero
  have e : P.det = (-1)^Fintype.card I * P.det := by
    conv_lhs => rw [← det_transpose, t, det_neg]
  rw [Fintype.card_coe, h1] at e
  by_contra ho
  rw [Nat.not_even_iff_odd] at ho
  rw [ho.neg_one_pow] at e
  exact d (by linear_combination (1/2:ℂ) * e)

/-- Existence of low rank tables of every order in the model. -/
def Ground (L : Finset ℂ) (k : Kind) (C : ℝ) : Prop := ∀ b : ℕ, 1 ≤ b → ∃ (γ : ℕ → ℕ → ↥L) (δ : ℕ → ℂ), (∀ i < b, k.diag L (δ i)) ∧
  ((tab k b γ δ).rank : ℝ) ≤ C * (b:ℝ)^((2:ℝ)/3)

theorem ground_zero {L : Finset ℂ} (h0 : (0:ℂ) ∈ L) (k : Kind) : Ground L k 1 := by
  intro b hb
  refine ⟨fun _ _ => ⟨0, h0⟩, fun _ => 0, fun i _ => by cases k <;> simp [Kind.diag, h0], ?_⟩
  have : tab k b (fun _ _ => (⟨0, h0⟩ : ↥L)) (fun _ => 0) = 0 := by ext i j; simp [mat]
  rw [this, rank_zero]; push_cast; positivity

theorem ground_free {L : Finset ℂ} (hL : 2 ≤ L.card) : Ground L .free 1 := by
  intro b hb
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < L.card by omega)
  refine ⟨fun _ _ => ⟨c, hc⟩, fun _ => c, fun i _ => hc, ?_⟩
  have := rank_classes (univ : Finset Unit) (tab .free b (fun _ _ => (⟨c, hc⟩ : ↥L)) (fun _ => c)) (fun _ => ()) (fun _ => mem_univ _)
    (fun _ _ => c) fun i j => by simp [mat, Kind.sign]
  have h1 : ((tab .free b (fun _ _ => (⟨c, hc⟩ : ↥L)) (fun _ => c)).rank : ℝ) ≤ 1 := by exact_mod_cast this
  rw [one_mul]
  exact h1.trans (Real.one_le_rpow (by exact_mod_cast hb) (by norm_num))

end FiniteMath.SymmTypes
