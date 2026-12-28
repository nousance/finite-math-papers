module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical Topology

/-- For the rank target t of Theorem 2, exclude short nonzero relations on
both sides of an iid (t+a) by (t+b) matrix. The remaining rank deficit has
a strict exponential gap below the cutoff, uniformly over the law. -/
theorem unbordered_deficit_gap :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
    ∃ s : ℕ, ∃ c w : ℝ, 2 ≤ s ∧ 0 < c ∧ c < (1/2 : ℝ)^(a+b-1) ∧ 0 < w ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (t : ℝ)*δ^2 ≤ T →
      (∑ x : Fin (t+b) → Fin (t+a) → Fin 3,
        let A := (Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)).map (Int.castRingHom ℝ)
        if A.rank ≤ t ∧
            (∀ u : Fin (t+a) → ℝ, u ᵥ* A = 0 → u ≠ 0 →
              s < (univ.filter fun i => u i ≠ 0).card) ∧
            (∀ v : Fin (t+b) → ℝ, A *ᵥ v = 0 → v ≠ 0 →
              s < (univ.filter fun j => v j ≠ 0).card)
        then ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
        else 0) ≤ c^t := by
  sorry

/-- With p prescribed rows and q prescribed columns, count support only
on the remaining coordinates. The exclusions force the prescribed rows
and columns to be independent. Take the supremum over all sizes up to K
and all real border entries before the limsup. One cutoff s works for
every fixed K and every admissible sequence of laws. -/
theorem prescribed_border_limsup :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
    ∃ s : ℕ, 2 ≤ s ∧ ∀ K : ℕ, ∀ ρ δ : ℕ → ℝ,
    (∀ᶠ t in atTop, 0 ≤ ρ t) → Tendsto ρ atTop (𝓝 0) →
    (∀ᶠ t : ℕ in atTop, (t : ℝ)*(δ t)^2 ≤ T) →
    limsup (fun t : ℕ =>
      (sSup {v : ℝ | ∃ p q m l : ℕ, p ≤ K ∧ q ≤ K ∧ p+m = t+a ∧ q+l = t+b ∧
        ∃ (C : Matrix (Fin p) (Fin q) ℝ) (F : Matrix (Fin p) (Fin l) ℝ)
          (G : Matrix (Fin m) (Fin q) ℝ),
          v = ∑ x : Fin l → Fin m → Fin 3,
            let X : Matrix (Fin m) (Fin l) ℤ := Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)
            let A := Matrix.fromBlocks C F G (X.map (Int.castRingHom ℝ))
            if A.rank ≤ t ∧
                (∀ u : Fin p ⊕ Fin m → ℝ, u ᵥ* A = 0 → u ≠ 0 →
                  s < (univ.filter fun i : Fin m => u (.inr i) ≠ 0).card) ∧
                (∀ w : Fin q ⊕ Fin l → ℝ, A *ᵥ w = 0 → w ≠ 0 →
                  s < (univ.filter fun j : Fin l => w (.inr j) ≠ 0).card)
            then ∏ j, ∏ i, ![ρ t, (1-ρ t)*(1/2+δ t), (1-ρ t)*(1/2-δ t)] (x j i)
            else 0}) ^ (t : ℝ)⁻¹) atTop ≤ (1/2 : ℝ)^(a+b-1) := by
  sorry

end FiniteMath.Boundary.Verification
