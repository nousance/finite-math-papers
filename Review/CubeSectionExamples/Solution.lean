module

public import Review.CubeSectionLanguageProof.ArityThree
public import Review.CubeSectionLanguageProof.CloneBounded
public import Review.CubeSectionLanguageProof.Modular

@[expose] public section

/-! # Three examples of constraint languages: the proofs

The definitions are those of `Challenge.lean`, in `CubeSectionLanguageProof/ExampleStatement.lean`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionExamples

open Finset Filter Real Matrix
open scoped Classical

-- The proof modules import the field structure of `ZMod 3`, the statement file does not. Without this
-- line the sums modulo three in the last theorem would be read in the field, not in the ring.
attribute [-instance] ZMod.instField

/-- Proposition 11.6: for a language of arity at most three, (CA) holds if it has no clause with three
literals. If it has one, then `2^k + a` is a count on `k + 1` variables for every `a ∈ Γ(k)`, `k ≥ 1`,
and no polynomial in `k` bounds the number of counts on `k + 1` variables that are at least `2^k`. -/
theorem arity_three (L : Set Relation) (hL : ∀ R ∈ L, R.arity ≤ 3) :
    (L ∩ clauses3 = ∅ → CA L) ∧
    ((L ∩ clauses3).Nonempty →
      (∀ k, 1 ≤ k → ∀ a ∈ graphs k, 2^k + a ∈ counts L (k+1)) ∧
      ¬ ∃ C e : ℕ, ∀ᶠ k in atTop, {a ∈ counts L (k+1) | 2^k ≤ a}.ncard ≤ C * (k+1)^e) := Bridge.arity_three_proof L hL

#print axioms arity_three

/-- Proposition 11.8: `Pol({OR₂, P₃})` and `Pol({OR₂, P₃, OR₃})` both consist of the projections; the
first language satisfies (CA), and the second does not. -/
theorem clone_bounded :
    Pol {or2, parity3} = projections ∧ Pol {or2, parity3, or3} = projections ∧
    CA {or2, parity3} ∧ ¬ CA {or2, parity3, or3} := Bridge.clone_bounded_proof

#print axioms clone_bounded

/-- Proposition 11.9: `𝓜` satisfies (CA); for every `α > 0` at most
`∑_{c=0}^{⌊log₂(1/α)⌋} 3^c (k+1)^(3^c-1)` counts on `k` variables are at least `α 2^k` (no count
if `α > 1`); for `m ≡ 3` modulo six the equation `x₁ + ⋯ + x_m ≡ 0` modulo three has `(2^m-2)/3`
solutions, a number with `(m-1)/2` binary ones; and the densities `(1 - 2^(1-m))/3` of these counts,
at `m = 6n + 3`, increase strictly with `n`. -/
theorem modular_counts :
    CA modular ∧
    (∀ α : ℝ, 0 < α → ∀ k, {q ∈ counts modular k | α * 2^k ≤ q}.ncard ≤
      ∑ c ∈ range (⌊logb 2 (1/α)⌋ + 1).toNat, 3^c * (k+1)^(3^c - 1)) ∧
    (∀ m, m % 6 = 3 →
      #(univ.filter fun x : Fin m → ZMod 2 => ∑ i, ((x i).val : ZMod 3) = 0) = (2^m - 2) / 3 ∧
      (Nat.digits 2 ((2^m - 2) / 3)).count 1 = (m - 1) / 2) ∧
    StrictMono fun n : ℕ => ((2:ℝ)^(6*n+3) - 2) / 3 / 2^(6*n+3) := Modular.modular_counts_proof

#print axioms modular_counts

end FiniteMath.Verification.CubeSectionExamples
