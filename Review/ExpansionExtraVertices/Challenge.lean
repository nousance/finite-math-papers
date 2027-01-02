module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Extra sign vectors in a random span

Theorem "extra vertices" and the proposition behind it in The second term in the singularity
probability of a random sign matrix. The sample has r rows of length n, uniformly in
1 ≤ r < n. The entries are independent fair signs in the theorem. In the proposition they have
values 0, +1 and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionExtraVertices

open Filter Finset Topology
open scoped Classical

variable {n r : ℕ}

/-- The base ν. -/
def nu : ℝ := 3/4 * Real.exp (-(1/10^12))

/-- The base ν is below 3/4. -/
theorem nu_lt : 0 < nu ∧ nu < 3/4 := by
  sorry

/-! ## Extra vertices and signed triples -/

/-- A vector of signs. -/
def SignVector (v : Fin n → ℤ) : Prop := ∀ j, v j = 1 ∨ v j = -1

/-- An extra vertex: a sign vector in the real span of the rows that differs from every row and
its negative. -/
def Extra (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  SignVector v ∧ (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ∧
    ∀ i, v ≠ A i ∧ v ≠ -A i

/-- Three distinct row indices with signs. -/
def Triple (S : Finset (Fin r)) (ε : Fin r → ℤ) : Prop :=
  S.card = 3 ∧ ∀ i, ε i = 1 ∨ ε i = -1

/-- The signed sum of the three rows. The triple succeeds if it is a sign vector. -/
def tripleSum (A : Fin r → Fin n → ℤ) (S : Finset (Fin r)) (ε : Fin r → ℤ) (j : Fin n) : ℤ :=
  ∑ i ∈ S, ε i * A i j

/-- The same signed triple up to simultaneous reversal. -/
def Same (S : Finset (Fin r)) (ε : Fin r → ℤ) (S' : Finset (Fin r)) (ε' : Fin r → ℤ) : Prop :=
  S' = S ∧ ((∀ i ∈ S, ε' i = ε i) ∨ ∀ i ∈ S, ε' i = -ε i)

/-- All extra vertices are sums of successful triples, at most one triple succeeds, and both
signs of the sum of a successful triple are extra. -/
def Regular (A : Fin r → Fin n → ℤ) : Prop :=
  (∀ v, Extra A v → ∃ S ε, Triple S ε ∧ v = tripleSum A S ε) ∧
  (∀ S ε S' ε', Triple S ε → SignVector (tripleSum A S ε) → Triple S' ε' →
    SignVector (tripleSum A S' ε') → Same S ε S' ε') ∧
  ∀ S ε, Triple S ε → SignVector (tripleSum A S ε) →
    Extra A (tripleSum A S ε) ∧ Extra A (-tripleSum A S ε)

/-- The extra vertices are one opposite pair, given by a signed triple that is unique up to
simultaneous reversal. -/
def OnePair (A : Fin r → Fin n → ℤ) : Prop :=
  ∃ S ε, Triple S ε ∧ (∀ v, Extra A v ↔ v = tripleSum A S ε ∨ v = -tripleSum A S ε) ∧
    ∀ S' ε', Triple S' ε' → Extra A (tripleSum A S' ε') → Same S ε S' ε'

/-! ## The sample -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The probability of an event for r independent rows of length n. -/
def probability (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, if E (fun i j => letter (X i j)) then
    ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The probability t_j that a signed sum of three independent copies, j of them with a minus
sign, is 1 or −1. -/
def success (ρ δ : ℝ) (j : ℕ) : ℝ :=
  ∑ x : Fin 3 → Fin 3, if |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1 then
    ∏ i, entry ρ δ (x i) else 0

/-- The expected number T_r of successful triples. -/
def tripleMean (ρ δ : ℝ) (r n : ℕ) : ℝ :=
  r.choose 3 * (success ρ δ 0 ^ n + 3 * success ρ δ 1 ^ n)

/-- The proposition on triples. The constant and the onset in n do not depend on r. -/
theorem triples {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r, 1 ≤ r → r < n →
      |probability r n (ρ n) (δ n) (fun A => ∃ v, Extra A v) - tripleMean (ρ n) (δ n) r n| ≤
        C * nu^n ∧
      probability r n (ρ n) (δ n) (fun A => ¬ Regular A) ≤ C * nu^n := by
  sorry

/-! ## Fair signs -/

/-- The probability of an event for r independent uniform sign vectors. -/
def fair (r n : ℕ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ((univ.filter fun x : Fin r → Fin n → Bool =>
    E fun i j => if x i j then 1 else -1).card : ℝ) / 2^(r*n)

/-- Theorem "extra vertices". The constant and the onset in n do not depend on r. -/
theorem extra_vertices : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r, 1 ≤ r → r < n →
    |fair r n (fun A => ∃ v, Extra A v) - 4 * r.choose 3 * (3/4)^n| ≤ C * nu^n ∧
    fair r n (fun A => (∃ v, Extra A v) ∧ ¬ OnePair A) ≤ C * nu^n := by
  sorry

end FiniteMath.Verification.ExpansionExtraVertices
end
