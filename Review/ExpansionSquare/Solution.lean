module

public import Review.ExpansionProof.Singularity

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical

/-- Among the 2^(n*n) Boolean arrays, count sign matrices singular over the reals.
Every distinct row pair and every distinct column pair must have both an agreement
and a disagreement. -/
theorem fair_sign_gap :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      (((univ : Finset (Fin n → Fin n → Bool)).filter fun x =>
        let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
        M.rank < n ∧
          (∀ j k : Fin n, j ≠ k → (∃ i, x i j ≠ x i k) ∧ (∃ i, x i j = x i k)) ∧
          (∀ i k : Fin n, i ≠ k → (∃ j, x i j ≠ x k j) ∧ (∃ j, x i j = x k j))).card : ℝ)
        / 2 ^ (n*n) ≤ c ^ n := by
  obtain ⟨c,hc,hc',h⟩ := fair_square_bound
  refine ⟨c,hc,hc',h.mono ?_⟩
  intro n hn
  refine le_trans (le_of_eq ?_) hn
  congr 3

#print axioms fair_sign_gap

/-- A single strict base and a positive window work for every large size and
every law in the bias budget. The tests exclude zero, equal and opposite rows
and columns. -/
theorem rare_zero_gap :
    ∀ T : ℝ, 0 ≤ T →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ)*δ^2 ≤ T →
        (∑ x : Fin n → Fin n → Fin 3,
          let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)
          if (A.map (Int.castRingHom ℝ)).rank < n ∧
              ((∀ j, (fun i => A i j) ≠ 0) ∧
               ∀ j k, j ≠ k → (fun i => A i j) ≠ (fun i => A i k) ∧
                 (fun i => A i j) ≠ -(fun i => A i k)) ∧
              ((∀ i, (fun j => A i j) ≠ 0) ∧
               ∀ i k, i ≠ k → (fun j => A i j) ≠ (fun j => A k j) ∧
                 (fun j => A i j) ≠ -(fun j => A k j))
          then ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
          else 0) ≤ c ^ n := by
  intro T hT
  obtain ⟨w,c,hw,hc,hc',h⟩ := strict_square_bound T hT
  refine ⟨w,c,hw,hc,hc',h.mono ?_⟩
  intro n hn ρ δ hr hr' hd
  refine le_trans (le_of_eq ?_) (hn ρ δ hr hr' hd)
  refine sum_congr rfl fun x _ => ?_
  symm
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

#print axioms rare_zero_gap

end FiniteMath.Boundary.Verification
