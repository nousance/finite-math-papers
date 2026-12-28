module

public import Review.ExpansionProof.Deletion
public import Review.ExpansionProof.LawBridge
public import Review.ExpansionClearing.Solution

@[expose] public section

/-! # A deletion pivot for the concrete ternary law -/

noncomputable section
namespace FiniteMath.Boundary

open Finset FiniteMath.Review FiniteMath.Review.ExpansionIndex
open scoped Classical

variable {m l : ℕ}

private theorem clears_deleted (x : Sample (m+1) l) (i : Fin (m+1)) {h : ℕ}
    (hc : clears (mat (dropRow i x)) h) :
    Clearing.Clears (Clearing.deleted (mat x) i) (h : ℤ) := by
  intro j
  obtain ⟨v, hv⟩ := hc j
  refine ⟨v, fun k => ?_⟩
  have e := congrFun hv k
  rw [Pi.single_apply] at e
  exact e

/-- Apply the all-center atom estimate to a unit left normal before choosing
the row. The resulting inequality holds for every positive clearing integer. -/
theorem exists_clearing_pivot (x : Sample (m+1) (m+1)) (u : Fin (m+1) → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hn : normal x u) (ρ δ a : ℝ)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hAtom : ∀ z, ExpansionInput.freshAtom ρ δ u z ≤ a) :
    ∃ i : Fin (m+1), u i ≠ 0 ∧ ∀ h : ℕ, 0 < h → clears (mat (dropRow i x)) h →
      1 ≤ a * (2 * ((m+1 : ℕ) : ℝ) * h + 1) := by
  let μ := colMass (m := m+1) ρ (pos ρ δ) (neg ρ δ)
  have hμ : Clearing.IsLaw μ :=
    ⟨colMass_nonneg hρ (pos_nonneg hρ₁ hδ) (neg_nonneg hρ₁ hδ),
      colMass_sum (pos_neg_sum ρ δ) _⟩
  have hX : ∀ y : Word (m+1), ∀ k, |vector y k| ≤ 1 := by
    intro y k
    change |letter (y k)| ≤ 1
    generalize y k = t
    fin_cases t <;> norm_num [letter]
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hker : ∀ j, (∑ k, u k * (mat x k j : ℝ)) = 0 := by
    intro j
    simpa only [mat, Matrix.of_apply, mul_comm] using hn j
  have hp : ∀ z, Clearing.atom μ (fun y => ∑ k, u k * (vector y k : ℝ)) z ≤ a := by
    intro z
    rw [Clearing.atom, sum_filter]
    simpa only [μ, mul_comm] using (Input_atom ρ δ u z).trans_le (hAtom z)
  obtain ⟨i, hi, _, hh⟩ := Clearing.exists_deletion_height (M := mat x) hu₀ hker μ hμ
    vector hX hp
  refine ⟨i, hi, fun h hpos hc => ?_⟩
  simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using
    hh (h : ℤ) (by exact_mod_cast hpos) (clears_deleted x i hc)

end FiniteMath.Boundary
end
