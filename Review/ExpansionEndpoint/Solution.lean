module

public import Review.ExpansionProof.Endpoint

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical

open Asymptotics

/-- Every Boolean array is one equally likely sign matrix. All ranks are real. -/
noncomputable def signProbability (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (((univ : Finset (Fin n → Fin n → Bool)).filter fun x =>
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
    P A.rank).card : ℝ) / 2^(n*n)

noncomputable def largerTerms (n : ℕ) : ℝ :=
  (24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * (1/4)^n +
  (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * (3/16)^n +
  (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) * (5/32)^n +
  (4480 * (n.choose 8 : ℝ) + 8960 * n.choose 7) * (9/64)^n +
  (23040 * (n.choose 10 : ℝ) + 18432 * n.choose 9) * (35/256)^n

noncomputable def tailCoefficient (n : ℕ) : ℝ :=
  53760 * (n.choose 8 : ℝ) + 6720 * n.choose 7 + 4800 * n.choose 6 -
    1440 * n.choose 5 - 96 * n.choose 4

noncomputable def pointCoefficient (n : ℕ) : ℝ :=
  53760 * (n.choose 8 : ℝ) + 6720 * n.choose 7 + 4560 * n.choose 6 -
    1600 * n.choose 5 - 112 * n.choose 4

/-- One exponential error base works simultaneously for corank at least two
and exact corank two. The sixth polynomial has three different coefficients. -/
theorem corank_two_six_terms :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/8 ∧ ∀ᶠ n : ℕ in atTop,
      |signProbability n (fun r => r+2 ≤ n) -
        (largerTerms n + tailCoefficient n * (1/8)^n)| ≤ θ^n ∧
      |signProbability n (fun r => r+2 = n) -
        (largerTerms n + pointCoefficient n * (1/8)^n)| ≤ θ^n := by
  obtain ⟨θ,hθ,hθ',h⟩ := sign_rank_two
  refine ⟨θ,hθ,hθ',h.mono ?_⟩
  intro n hn
  have h₁ : tailCoefficient n = Expansion.Sixth.sixthCoeff n 1 := by
    unfold tailCoefficient Expansion.Sixth.sixthCoeff
    ring
  have h₀ : pointCoefficient n = Expansion.Sixth.sixthCoeff n 0 := by
    unfold pointCoefficient Expansion.Sixth.sixthCoeff
    ring
  rw [h₁,h₀]
  exact hn

#print axioms corank_two_six_terms

/-- The two remainders have the same asymptotic equivalent after removing the
five larger bases. -/
theorem corank_two_after_five :
    ((fun n => signProbability n (fun r => r+2 ≤ n) - largerTerms n)
      ~[atTop] (fun n => (4/3 : ℝ) * (n : ℝ)^8 * (1/8)^n)) ∧
    ((fun n => signProbability n (fun r => r+2 = n) - largerTerms n)
      ~[atTop] (fun n => (4/3 : ℝ) * (n : ℝ)^8 * (1/8)^n)) := by
  exact sign_after_five

#print axioms corank_two_after_five

end FiniteMath.Boundary.Verification
