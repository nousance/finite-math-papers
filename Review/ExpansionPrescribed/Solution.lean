module

public import Review.ExpansionProof.Prescribed

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical

/-- The first p rows and q columns have arbitrary fixed real entries.
On each side every nonzero relation uses more than s random positions.
In particular, no relation is supported on prescribed positions alone.
The cutoff s precedes the exponential slack and the size cap K. -/
theorem prescribed_border_tail :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
    ∃ s : ℕ, 2 ≤ s ∧ ∀ c : ℝ, (1/2 : ℝ)^(a+b-1) < c →
    ∃ w : ℝ, 0 < w ∧ ∀ K : ℕ, ∀ᶠ t : ℕ in atTop,
      ∀ p q m l : ℕ, p ≤ K → q ≤ K → p+m = t+a → q+l = t+b →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (t : ℝ)*δ^2 ≤ T →
      ∀ (C : Matrix (Fin p) (Fin q) ℝ) (F : Matrix (Fin p) (Fin l) ℝ)
        (G : Matrix (Fin m) (Fin q) ℝ),
        (∑ x : Fin l → Fin m → Fin 3,
          let X : Matrix (Fin m) (Fin l) ℤ := Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)
          let A := Matrix.fromBlocks C F G (X.map (Int.castRingHom ℝ))
          if A.rank ≤ t ∧
              (∀ u : Fin p ⊕ Fin m → ℝ, u ᵥ* A = 0 → u ≠ 0 →
                s < (univ.filter fun i : Fin m => u (.inr i) ≠ 0).card) ∧
              (∀ v : Fin q ⊕ Fin l → ℝ, A *ᵥ v = 0 → v ≠ 0 →
                s < (univ.filter fun j : Fin l => v (.inr j) ≠ 0).card)
          then ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
          else 0) ≤ c^t := by
  intro a b ha hb T hT
  obtain ⟨s, hs, h⟩ := prescribed_tail a b ha hb T hT
  refine ⟨s, hs, ?_⟩
  intro c hc
  obtain ⟨w, hw, hw'⟩ := h c hc
  refine ⟨w, hw, fun K => ?_⟩
  filter_upwards [hw' K] with t ht p q m l hp hq hm hl ρ δ hρ hρ' hδ C F G
  refine le_trans (le_of_eq ?_) (ht p q m l hp hq hm hl ρ δ hρ hρ' hδ C F G)
  refine sum_congr rfl fun x _ => ?_
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  simp only [Prescribed.event, Prescribed.longLeft, Prescribed.array, Matrix.vecMul_transpose,
    twoSupport, Function.comp_apply, realMat, mat, vector, letter]

#print axioms prescribed_border_tail

end FiniteMath.Boundary.Verification
