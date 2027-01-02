module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

/-!
# The mean number of sign vectors in the span of n − 1 random rows

The corollary on the mean in The second term in the singularity probability of a random sign
matrix. The sample has r = n − 1 rows of length n. The entries are independent with values 0, +1
and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ), or independent fair signs.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionVertexMean

open Filter Finset Topology Asymptotics
open scoped Classical

variable {n r : ℕ}

/-- The base ν. -/
def nu : ℝ := 3/4 * Real.exp (-(1/10^12))

/-- The base ν is below 3/4. -/
theorem nu_lt : 0 < nu ∧ nu < 3/4 := by
  sorry

/-- The number S of all sign vectors in the real span of the rows. A true bit denotes +1. -/
def vertices (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun b : Fin n → Bool =>
    (fun j => if b j then (1:ℝ) else -1) ∈
      Submodule.span ℝ (Set.range fun i j => (A i j : ℝ))).card

/-! ## Varying laws -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The mean of a function of r independent rows of length n. -/
def mean (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℕ) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, (f fun i j => letter (X i j)) * ∏ i, ∏ j, entry ρ δ (X i j)

/-- The probability that a signed sum of k independent copies, j of them with a minus sign,
vanishes. This is p_j for k = 2 and w_j for k = 4. -/
def vanish (ρ δ : ℝ) (k j : ℕ) : ℝ :=
  ∑ x : Fin k → Fin 3, if ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0 then
    ∏ i, entry ρ δ (x i) else 0

/-- The probability t_j that a signed sum of three independent copies, j of them with a minus
sign, is 1 or −1. -/
def success (ρ δ : ℝ) (j : ℕ) : ℝ :=
  ∑ x : Fin 3 → Fin 3, if |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1 then
    ∏ i, entry ρ δ (x i) else 0

/-- The expected number T_r of successful triples. -/
def tripleMean (ρ δ : ℝ) (r n : ℕ) : ℝ :=
  r.choose 3 * (success ρ δ 0 ^ n + 3 * success ρ δ 1 ^ n)

/-- The four terms of the mean. -/
def leading (ρ δ : ℝ) (r n : ℕ) : ℝ :=
  2 * r * (1-ρ)^n + 2 * tripleMean ρ δ r n +
    2^(n-1) * n.choose 2 * (vanish ρ δ 2 0 ^ r + vanish ρ δ 2 1 ^ r) +
    3/8 * 2^n * n.choose 4 * (vanish ρ δ 4 0 ^ r + 4 * vanish ρ δ 4 1 ^ r + 3 * vanish ρ δ 4 2 ^ r)
/-- The mean of S for r = n − 1. -/
theorem vertex_mean {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) :
    (fun n : ℕ => mean (n-1) n (ρ n) (δ n) vertices - leading (ρ n) (δ n) (n-1) n)
      =O[atTop] fun n => nu^n := by
  sorry

/-! ## Fair signs -/

/-- The mean of a function of r independent uniform sign vectors. -/
def fairMean (r n : ℕ) (f : (Fin r → Fin n → ℤ) → ℕ) : ℝ :=
  (∑ x : Fin r → Fin n → Bool, (f fun i j => if x i j then 1 else -1 : ℝ)) / 2^(r*n)
/-- The mean of S for fair signs and r = n − 1. -/
theorem fair_vertex_mean :
    (fun n : ℕ => fairMean (n-1) n vertices -
        (((n:ℝ)-1) * (n+2) + 8 * ((n-1).choose 3 + n.choose 4) * (3/4)^n))
      =O[atTop] fun n => nu^n := by
  sorry

end FiniteMath.Verification.ExpansionVertexMean
end
