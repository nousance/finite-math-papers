module

public import Review.ExpansionProof.Smith
public import Review.ExpansionProof.Square
public import Review.ExpansionProof.TwoSide
public import Review.ExpansionProof.PrescribedBase

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical Topology

private theorem no_short_row {m l : ℕ} (x : Sample m l) (s : ℕ) :
    (∀ u : Fin m → ℝ, u ᵥ* realMat x = 0 → u ≠ 0 →
      s < (univ.filter fun i => u i ≠ 0).card) ↔ ¬rowLocal 1 s x := by
  constructor
  · intro h hr
    obtain ⟨u, hu, hn, hs⟩ := (rowLocal_one_iff_normal x s).mp hr
    exact (h u ((normal_iff_vecMul_eq_zero x u).mp hu) hn).not_ge hs
  · intro h u hu hn
    exact ((normal_iff_vecMul_eq_zero x u).mpr hu).long_support hn h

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
  intro a b ha hb T hT
  obtain ⟨s, c, w, hs, hc, hc', hw, h⟩ :=
    two_side_gap (square_gap_of_smith smith_tail) a b ha hb T hT
  refine ⟨s, c, w, hs, hc, hc', hw, ?_⟩
  filter_upwards [h] with t ht ρ δ hρ hρ' hδ
  refine le_trans (le_of_eq ?_) (ht ρ δ hρ hρ' hδ)
  refine sum_congr rfl fun x _ => ?_
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  have hcol := no_short_row (transpose x) s
  simp only [realMat_transpose, Matrix.vecMul_transpose] at hcol
  exact and_congr_right' (and_congr (no_short_row x s) hcol)

#print axioms unbordered_deficit_gap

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
  intro a b ha hb T hT
  obtain ⟨s, hs, h⟩ := prescribed_expBase a b ha hb T hT
  refine ⟨s, hs, ?_⟩
  intro K ρ δ hρ hρ' hδ
  have hlim := h K ρ δ hρ hρ' hδ
  simpa only [Prescribed.worstMass, Prescribed.masses, Prescribed.Block, prob, weight,
    colMass, pos, neg, Prescribed.event, Prescribed.longLeft, Prescribed.array,
    Matrix.vecMul_transpose, twoSupport, Function.comp_apply, realMat, mat, vector,
    letter] using hlim

#print axioms prescribed_border_limsup

end FiniteMath.Boundary.Verification
