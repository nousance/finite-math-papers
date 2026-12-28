module

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

/-! # The finite sums at a fixed cutoff and the two rank formulas -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Filter
open scoped Classical
open FiniteMath.Review.ExpansionIndex

variable {D : Bool} {B : ℝ} {m k : ℕ}

/-- The weights count each nonempty principal ideal once. -/
def w (i : Witness D B m k) : ℝ :=
  (Incidence.exists_weights (Witness D B m k)).choose i

theorem w_spec (j : Witness D B m k) :
    (∑ i, if i ≤ j then w i else 0) = 1 :=
  (Incidence.exists_weights (Witness D B m k)).choose_spec j

theorem w_rec (j : Witness D B m k) :
    w j = 1 - ∑ i ∈ univ.filter (fun i => i < j), w i := by
  rw [eq_sub_iff_add_eq, ← w_spec j]
  rw [sum_filter, show w j = ∑ i, if i = j then w i else 0 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst i
    simp
  · simp [h, lt_iff_le_and_ne]

/-- The finite incidence sum on m labels for defect k and l columns. -/
def Z (D : Bool) (B : ℝ) (m k l : ℕ) (r p b : ℝ) : ℝ :=
  ∑ i : Witness D B m k, w i * actual r p b (space i) ^ l

/-- Both orientations use the same cutoff and the same entry law. -/
def sides (D : Bool) (B : ℝ) (m n a b : ℕ) (ρ δ : ℝ) : ℝ :=
  Z D B m a n ρ (pos ρ δ) (neg ρ δ) + Z D B n b m ρ (pos ρ δ) (neg ρ δ)

/-- The rank probabilities at dimensions t+a and t+b. The point formula
subtracts the next tail, whose list still uses the original cutoff. -/
def formulas (D : Bool) (a b t : ℕ) (ρ δ θ : ℝ) : Prop :=
  let B := (1 / 2 : ℝ) ^ (a + b - 1)
  let m := t + a
  let n := t + b
  let Z₀ := sides D B m n a b ρ δ
  let Z₁ := sides D B m n (a + 1) (b + 1) ρ δ
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank ≤ t) - Z₀| ≤ θ ^ n ∧
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank = t) -
    (Z₀ - Z₁)| ≤ θ ^ n

/-- Uniform form of the finite expansion. When zeros have zero mass either
the sign or the ternary grid can be used. -/
def FiniteExpansion : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ (T : ℝ) (D : Bool),
    ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < (1 / 2 : ℝ) ^ (a + b - 1) ∧ 0 < ρ₀ ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ) * δ ^ 2 ≤ T →
        (D = true ∨ ρ = 0) → formulas D a b t ρ δ θ

end FiniteMath.Boundary.Expansion
end
