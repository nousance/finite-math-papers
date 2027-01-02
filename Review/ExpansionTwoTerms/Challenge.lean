module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Two terms of the singularity probability

Theorems "two terms" and "varying law" of The second term in the singularity probability of a
random sign matrix. In the first the entries are independent fair signs. In the second they are
independent with values 0, +1 and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionTwoTerms

open Filter Finset Matrix Topology Asymptotics
open scoped Classical

/-- The base θ found in the proof. -/
def theta : ℝ := 3/8 * Real.exp (-(5/10^12))

/-- The base θ is below 3/8. -/
theorem theta_lt : 0 < theta ∧ theta < 3/8 := by
  sorry

/-- The rank over the real numbers. -/
def realRank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ := (A.map ((↑) : ℤ → ℝ)).rank

/-- The event D_k: the rows at k distinct indices, or the columns at k distinct indices, sum to
zero after sign changes. -/
def Signed {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ((∀ j, ∑ i ∈ S, ε i * A i j = 0) ∨ ∀ i, ∑ j ∈ S, ε j * A i j = 0)

/-! ## Fair signs -/

/-- The sign matrix of an array of coin tosses. -/
def signs {n : ℕ} (x : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if x i j then 1 else -1

/-- The probability of an event for independent fair signs. -/
def fair (n : ℕ) (E : Matrix (Fin n) (Fin n) ℤ → Prop) : ℝ :=
  ((univ.filter fun x : Fin n → Fin n → Bool => E (signs x)).card : ℝ) / 2^(n*n)

/-- The contribution of the pairs. -/
def pairTerm (n : ℕ) : ℝ := 4 * n.choose 2 * (1/2)^n

/-- The contribution of the fours. -/
def fourTerm (n : ℕ) : ℝ := 16 * n.choose 4 * (3/8)^n

/-- Theorem "two terms": singularity, rank n − 1, and singularity outside D₂ and outside
D₂ ∪ D₄. -/
theorem two_terms :
    ((fun n : ℕ => fair n (fun A => realRank A < n) - (pairTerm n + fourTerm n))
      =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => fair n (fun A => realRank A + 1 = n) - (pairTerm n + fourTerm n))
      =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => fair n (fun A => realRank A < n ∧ ¬ Signed 2 A) - fourTerm n)
      =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => fair n (fun A => realRank A < n ∧ ¬ (Signed 2 A ∨ Signed 4 A)))
      =O[atTop] fun n => theta^n) := by
  sorry

/-! ## Varying laws -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The matrix with the listed rows. -/
def matrix {n : ℕ} (X : Fin n → Fin n → Fin 3) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => letter (X i j)

/-- The probability of an event for independent entries. -/
def probability (n : ℕ) (ρ δ : ℝ) (E : Matrix (Fin n) (Fin n) ℤ → Prop) : ℝ :=
  ∑ X : Fin n → Fin n → Fin 3, if E (matrix X) then ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The probability that a signed sum of k independent copies, j of them with a minus sign,
vanishes. This is p_j for k = 2 and w_j for k = 4. -/
def vanish (ρ δ : ℝ) (k j : ℕ) : ℝ :=
  ∑ x : Fin k → Fin 3, if ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0 then
    ∏ i, entry ρ δ (x i) else 0

/-- The contribution of the pairs. -/
def pairLaw (ρ δ : ℝ) (n : ℕ) : ℝ :=
  2 * n.choose 2 * (vanish ρ δ 2 0 ^ n + vanish ρ δ 2 1 ^ n)

/-- The contribution of the fours. -/
def fourLaw (ρ δ : ℝ) (n : ℕ) : ℝ :=
  2 * n.choose 4 * (vanish ρ δ 4 0 ^ n + 4 * vanish ρ δ 4 1 ^ n + 3 * vanish ρ δ 4 2 ^ n)

/-- Theorem "varying law", with the assertions about exclusions. -/
theorem varying_law {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) :
    ((fun n : ℕ => probability n (ρ n) (δ n) (fun A => realRank A < n) -
        (pairLaw (ρ n) (δ n) n + fourLaw (ρ n) (δ n) n)) =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => probability n (ρ n) (δ n) (fun A => realRank A + 1 = n) -
        (pairLaw (ρ n) (δ n) n + fourLaw (ρ n) (δ n) n)) =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => probability n (ρ n) (δ n) (fun A => realRank A < n ∧ ¬ Signed 2 A) -
        fourLaw (ρ n) (δ n) n) =O[atTop] fun n => theta^n) ∧
    ((fun n : ℕ => probability n (ρ n) (δ n)
        (fun A => realRank A < n ∧ ¬ (Signed 2 A ∨ Signed 4 A))) =O[atTop] fun n => theta^n) := by
  sorry

end FiniteMath.Verification.ExpansionTwoTerms
end
