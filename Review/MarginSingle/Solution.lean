module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.ZMod
public import Review.MarginSingleProof.Answer

@[expose] public section

/-! # One relation with prescribed targets

Paper 8, Lemma B in Section 14. The table has M rows and n columns, M ≤ n ≤ KM, and its entries are
independent with probability p of a one. The ring 𝒪 consists of the rational numbers with odd
denominators. The errors e^{o(n)} and e^{-ω(n)} are written with prescribed ε > 0 and D > 0, and
"pM + o(M) uniformly" with a constant θ > 0. All of them depend on η, K, δ, ε and D only. -/

noncomputable section
namespace FiniteMath.Verification.MarginSingle
open Finset
open scoped Real Classical

/-- Row sums r and column sums t. -/
def HasSums {M n : ℕ} (Y : Fin M → Fin n → Bool) (r : Fin M → ℕ) (t : Fin n → ℕ) : Prop :=
  (∀ i, #{j | Y i j = true} = r i) ∧ ∀ j, #{i | Y i j = true} = t j

/-- The probability of one table under independent entries. -/
def weight {M n : ℕ} (p : ℝ) (Y : Fin M → Fin n → Bool) : ℝ :=
  ∏ i, ∏ j, if Y i j then p else 1 - p

/-- The probability of prescribed line sums together with an event. -/
def prob {M n : ℕ} (p : ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) (E : (Fin M → Fin n → Bool) → Prop) : ℝ :=
  ∑ Y : Fin M → Fin n → Bool, if HasSums Y r t ∧ E Y then weight p Y else 0

/-- The normalizing factor B(M), with variance σ² = p (1 - p). -/
def B (p : ℝ) (M n : ℕ) : ℝ :=
  (2 * π * (p * (1 - p)) * M) ^ (-(n : ℝ) / 2) * (2 * π * (p * (1 - p)) * n) ^ (-(M : ℝ) / 2)

/-- The exponent of the last precision G_* = 2^⌊(1-δ) M H / log 2⌋. -/
def top (δ p : ℝ) (M : ℕ) : ℕ := ⌊(1 - δ) * M * Real.binEntropy p / Real.log 2⌋₊

/-- Reduction modulo 2^s of a rational number with odd denominator. -/
def reduce (s : ℕ) (x : ℚ) : ZMod (2 ^ s) := (x.num : ZMod (2 ^ s)) * (x.den : ZMod (2 ^ s))⁻¹

/-- An array modulo 2^s and a target list modulo 2^s. -/
abbrev Pair (M n s : ℕ) := (Fin M → ZMod (2 ^ s)) × (Fin n → ZMod (2 ^ s))

/-- There is a vector v over 𝒪 with entries 0 and 1 at two places, each parity occurring more than
⌊M^(1/4)⌋ times, such that (v, Yᵀ v) lies in the prescribed collection modulo each 2^s, s ≤ T. -/
def Witness {M n : ℕ} (T : ℕ) (𝒞 : ∀ s, Finset (Pair M n s)) (Y : Fin M → Fin n → Bool) : Prop :=
  ∃ v : Fin M → ℚ, (∀ i, Odd (v i).den) ∧ (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
    (∀ u : ZMod 2, ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ < #{i | ((v i).num : ZMod 2) = u}) ∧
      ∀ s ≤ T, (fun i => reduce s (v i), fun j => reduce s (∑ i, if Y i j then v i else 0)) ∈ 𝒞 s

/-- Lemma B. The collections are fixed before the table is drawn. Each has at most n g^(n-M+1) lists
for every array modulo g, and the last one contains at most N pairs. -/
theorem single_count {η K δ ε D : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hK : 0 < K) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (hε : 0 < ε) (hD : 0 < D) :
    ∃ θ > (0 : ℝ), ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → (n : ℝ) ≤ K * M →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        ∀ t : Fin n → ℕ, (∀ j, |(t j : ℝ) - p * M| ≤ θ * M) →
          ∀ 𝒞 : ∀ s, Finset (Pair M n s),
            (∀ s ≤ top δ p M, ∀ u, #{ω | (u, ω) ∈ 𝒞 s} ≤ n * (2 ^ s) ^ (n - M + 1)) →
              ∀ N : ℕ, #(𝒞 (top δ p M)) ≤ N →
                prob p (fun _ => a) t (Witness (top δ p M) 𝒞) ≤
                  B p M n * Real.exp (ε * n) *
                    (N * ((2 : ℝ) ^ top δ p M) ^ (1 - n : ℤ) + Real.exp (-(D * n))) := by
  obtain ⟨θ, h0, M₀, h⟩ := _root_.MarginSingle.single_count hη hη1 hK hδ hδ1 hε hD
  refine ⟨θ, h0, M₀, fun M n h1 h2 h3 p p1 p2 a ha t ht 𝒞 h4 N h5 => ?_⟩
  rw [show B p M n = MarginCost.norma p M n from MarginCost.Answer.B_eq p M n (by linarith) (by linarith)]
  exact h M n h1 h2 h3 p p1 p2 a ha t ht 𝒞 h4 N h5

end FiniteMath.Verification.MarginSingle

#print axioms FiniteMath.Verification.MarginSingle.single_count
