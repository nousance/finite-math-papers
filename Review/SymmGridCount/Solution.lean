module

public import Review.SymmGridProof.Choices
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Fixed finite alphabets, weights and alternating matrices

Paper 11, Proposition 9.1 ("weighted finite grids"). Entries come from a fixed finite pool of
complex numbers, `Aᵀ = εA` with `ε = 1` or `ε = -1`, and every strict upper position has its own
weights. The bounded-torsion Freiman-Ruzsa theorem at one prime is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmGridCount
open Finset Matrix
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `ℓ`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `ℓ` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (ℓ C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod ℓ)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod ℓ) (Fin d → ZMod ℓ)) (T : Finset (Fin d → ZMod ℓ)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- The complex matrices with `Aᵀ = εA` (ordinary transpose), with the entry at each strict upper
position `(i,j)` in its own set `A i j` and the diagonal entry at `i` in the set `D i`. For `ε = -1`
the transpose rule makes the diagonal zero. -/
def Admissible {n : ℕ} (ε : ℂ) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | Mᵀ = ε • M ∧ (∀ i j, i < j → M i j ∈ A i j) ∧ ∀ i, M i i ∈ D i}

/-- The weight of a matrix: the product of the weights `w i j (M i j)` over the strict upper
positions. -/
def weight {n : ℕ} (w : Fin n → Fin n → ℂ → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∏ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), w q.1 q.2 (M q.1 q.2)

/-- Proposition 9.1, first display and the supplement at ranks zero and one. Fix the pool `P` and the
interval `[a₁, a₂]` in `(1, ∞)`. At each strict upper position the elements of the pool have weights
in `[0,1]` with sum at most `a`, and the diagonal sets are prescribed from the pool enlarged by
zero. The total weight `W` of the matrices with `Aᵀ = εA` of rank at most `t` is at most
`a^(F(n,t) + K n t ω_t)` for `2 ≤ t ≤ n`, and at most `a^(K n)` for `t ≤ 1`, with one constant `K`.
The sum is over a finite set. -/
theorem weighted_grids (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C) (P : Finset ℂ) (a₁ a₂ : ℝ)
    (h₁ : 1 < a₁) :
    ∃ K : ℝ, ∀ a : ℝ, a₁ ≤ a → a ≤ a₂ → ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ (n t : ℕ) (w : Fin n → Fin n → ℂ → ℝ)
      (D : Fin n → Finset ℂ),
      (∀ i j, i < j → (∀ x ∈ P, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧ ∑ x ∈ P, w i j x ≤ a) →
      (∀ i, D i ⊆ insert 0 P) → t ≤ n →
      {M ∈ Admissible ε (fun _ _ => P) D | M.rank ≤ t}.Finite ∧
      (2 ≤ t → ∑ᶠ M ∈ {M ∈ Admissible ε (fun _ _ => P) D | M.rank ≤ t}, weight w M ≤
        a^(lead n t + K*((n:ℝ)*t*omega t))) ∧
      (t ≤ 1 → ∑ᶠ M ∈ {M ∈ Admissible ε (fun _ _ => P) D | M.rank ≤ t}, weight w M ≤ a^(K*n)) := by
  exact SymmGrid.weighted_upper ℓ C hFR P a₁ a₂ h₁

/-- Proposition 9.1, at most `a` choices at each strict upper position, each of weight one. -/
theorem choices_upper (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C) (P : Finset ℂ) (a₁ a₂ : ℝ)
    (h₁ : 1 < a₁) :
    ∃ K : ℝ, ∀ a : ℝ, a₁ ≤ a → a ≤ a₂ → ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ (n t : ℕ) (A : Fin n → Fin n → Finset ℂ)
      (D : Fin n → Finset ℂ), (∀ i j, i < j → A i j ⊆ P ∧ ((A i j).card : ℝ) ≤ a) →
      (∀ i, D i ⊆ insert 0 P) → 2 ≤ t → t ≤ n →
      ({M ∈ Admissible ε A D | M.rank ≤ t}.ncard : ℝ) ≤ a^(lead n t + K*((n:ℝ)*t*omega t)) := by
  exact SymmGrid.choices_upper ℓ C hFR P a₁ a₂ h₁

/-- Proposition 9.1, exactly `a` choices at each strict upper position, including zero, and a diagonal
that permits zero: the base-`a` logarithm of the count is `F(n,t) + O(n t ω_t)` up through rank `t`,
and also at rank `t` except for exact odd rank of alternating matrices. -/
theorem choices_exact (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C) (P : Finset ℂ) :
    ∃ K : ℝ, ∀ (n t a : ℕ) (ε : ℂ) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ),
      2 ≤ t → t ≤ n → 2 ≤ a → ε = 1 ∨ ε = -1 → (∀ i j, i < j → A i j ⊆ P ∧ (A i j).card = a ∧ 0 ∈ A i j) →
      (∀ i, D i ⊆ insert 0 P ∧ 0 ∈ D i) →
      (0 < {M ∈ Admissible ε A D | M.rank ≤ t}.ncard ∧
        |Real.logb a {M ∈ Admissible ε A D | M.rank ≤ t}.ncard - lead n t| ≤ K*((n:ℝ)*t*omega t)) ∧
      (ε = 1 ∨ Even t →
        0 < {M ∈ Admissible ε A D | M.rank = t}.ncard ∧
        |Real.logb a {M ∈ Admissible ε A D | M.rank = t}.ncard - lead n t| ≤ K*((n:ℝ)*t*omega t)) := by
  exact SymmGrid.choices_exact ℓ C hFR P

/-- Proposition 9.1, last display: alternating matrices with entries `-1, 0, 1`. -/
theorem ternary_count (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C) :
    ∃ K : ℝ, ∀ n t : ℕ, 2 ≤ t → t ≤ n →
      0 < {M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M ∧ (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ M.rank ≤ t}.ncard ∧
      |Real.logb 3 {M : Matrix (Fin n) (Fin n) ℂ | Mᵀ = -M ∧ (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
        M.rank ≤ t}.ncard - lead n t| ≤ K*((n:ℝ)*t*omega t) := by
  exact SymmGrid.ternary_count ℓ C hFR

end FiniteMath.Verification.SymmGridCount
