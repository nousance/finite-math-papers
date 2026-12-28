module

public import Review.ExpansionProof.SignRank

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical

/-- Among all Boolean sign arrays, the same strict error base works for real rank
less than n and for real rank exactly n−1. -/
theorem sign_singularity :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      let M := fun x : Fin n → Fin n → Bool =>
        (Matrix.of (fun i j => if x i j then (1 : ℝ) else -1) : Matrix (Fin n) (Fin n) ℝ)
      let main := 4 * (n.choose 2 : ℝ) * (1/2)^n
      |(((univ : Finset (Fin n → Fin n → Bool)).filter fun x => (M x).rank < n).card : ℝ)
        / 2^(n*n) - main| ≤ c^n ∧
      |(((univ : Finset (Fin n → Fin n → Bool)).filter fun x => (M x).rank = n-1).card : ℝ)
        / 2^(n*n) - main| ≤ c^n := by
  obtain ⟨c,hc,hc',h⟩ := sign_rank_one
  refine ⟨c,hc,hc',h.mono ?_⟩
  intro n hn
  constructor
  · refine le_trans (le_of_eq ?_) hn.1
    unfold fairRankProb
    congr 5
    apply congrArg (fun d => @Finset.filter _ _ d _)
    exact Subsingleton.elim _ _
  · refine le_trans (le_of_eq ?_) hn.2
    unfold fairRankProb
    congr 5
    apply congrArg (fun d => @Finset.filter _ _ d _)
    exact Subsingleton.elim _ _

#print axioms sign_singularity

/-- With a zero atom and a small conditional sign bias, the signed pair probabilities
are different. Both have to be included in the leading term. -/
theorem ternary_singularity :
    ∀ T : ℝ, 0 ≤ T →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ)*δ^2 ≤ T →
        let M := fun x : Fin n → Fin n → Fin 3 =>
          (Matrix.of (fun i j => ![(0 : ℤ),1,-1] (x j i))).map (Int.castRingHom ℝ)
        let w := fun x : Fin n → Fin n → Fin 3 =>
          ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
        let p := ρ^2 + (1-ρ)^2 * (1/2 + 2*δ^2)
        let q := ρ^2 + (1-ρ)^2 * (1/2 - 2*δ^2)
        let main := 2 * (n.choose 2 : ℝ) * (p^n + q^n)
        |(∑ x, if (M x).rank < n then w x else 0) - main| ≤ c^n ∧
        |(∑ x, if (M x).rank = n-1 then w x else 0) - main| ≤ c^n := by
  intro T hT
  obtain ⟨w,c,hw,hc,hc',h⟩ := ternary_rank_one T hT
  refine ⟨w,c,hw,hc,hc',h.mono ?_⟩
  intro n hn ρ δ hr hr' hd
  have h₁ := (hn ρ δ hr hr' hd).1
  have h₂ := (hn ρ δ hr hr' hd).2
  constructor
  · refine le_trans (le_of_eq ?_) h₁
    refine congrArg (fun z : ℝ => |z - _|) (sum_congr rfl fun x _ => ?_)
    symm
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · refine le_trans (le_of_eq ?_) h₂
    refine congrArg (fun z : ℝ => |z - _|) (sum_congr rfl fun x _ => ?_)
    symm
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

#print axioms ternary_singularity

end FiniteMath.Boundary.Verification
