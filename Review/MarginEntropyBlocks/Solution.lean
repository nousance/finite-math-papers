module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Review.MarginEntropyProof.Lists

@[expose] public section

/-! # Compatible blocks of binary tables

Paper 8, Lemmas 11.2 and 11.3. A row block has b rows and R columns, a column block
R rows and b columns. H(p) is the binary entropy in natural logarithms and
C_η = log(1/η). -/

noncomputable section
namespace FiniteMath.Verification.MarginEntropyBlocks
open Finset Matrix
open scoped Classical

/-- A binary table read in the field of order ℓ. -/
def residues (ℓ : ℕ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) (ZMod ℓ) :=
  Matrix.of fun i j => if A i j then 1 else 0

/-- A b by R block is balanced if its column averages deviate from p by at most ζn in total. -/
def Balanced (p ζ : ℝ) (n : ℕ) {b R : ℕ} (A : Fin b → Fin R → Bool) : Prop :=
  ∑ j, |(#{i | A i j = true} : ℝ) / b - p| ≤ ζ * n

/-- The entries of Y V X are 0 or 1. -/
def Compatible {ℓ b R : ℕ} (V : Matrix (Fin R) (Fin R) (ZMod ℓ))
    (X : Fin R → Fin b → Bool) (Y : Fin b → Fin R → Bool) : Prop :=
  ∀ i k, (residues ℓ Y * V * residues ℓ X) i k = 0 ∨ (residues ℓ Y * V * residues ℓ X) i k = 1

/-- Lemma 11.2. The constant depends on η, b, ζ, θ and ℓ only. -/
theorem joint_projection {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    (hζ : 0 < ζ) (hζ1 : ζ < 1) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 2 * 4 ^ b / θ < ℓ) :
    ∃ C : ℝ, ∀ p, η ≤ p → p ≤ 1 - η → ∀ n R : ℕ, R ≤ n →
      ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V →
        ∀ (𝒳 : Finset (Fin R → Fin b → Bool)) (𝒴 : Finset (Fin b → Fin R → Bool)),
          𝒳.Nonempty → 𝒴.Nonempty → (∀ X ∈ 𝒳, Balanced p ζ n fun i j => X j i) →
          (∀ Y ∈ 𝒴, Balanced p ζ n Y) →
          θ * (#𝒳 * #𝒴) < #{z ∈ 𝒳 ×ˢ 𝒴 | Compatible V z.1 z.2} →
            Real.log (#𝒳 * #𝒴) ≤
              b * R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * b * ζ * n + C := by
  obtain ⟨C, h⟩ := MarginEntropy.joint_blocks hη hη1 hb hζ hθ hθ1 hℓ
  exact ⟨C, fun p p1 p2 n R hR V hV 𝒳 𝒴 => h p p1 p2 n R hR V hV 𝒳 𝒴⟩

/-- Lemma 11.3, with the error o(n²) written with ε and a cutoff that depends on
η, b, ζ, τ, θ, ℓ and ε only. -/
theorem block_count {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {b : ℕ} (hb : 1 ≤ b) {ζ : ℝ}
    (hζ : 0 < ζ) (hζ1 : ζ < 1) {τ : ℝ} (hτ : 0 < τ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (small : 3 * b ^ 2 / τ < Real.log (1 / θ)) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 2 * 4 ^ b / θ < ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ R : ℕ, R ≤ n →
      ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V → ∀ u v : ℕ, u * b ≤ n → v * b ≤ n →
        (#{L : (Fin u → Fin b → Fin R → Bool) × (Fin v → Fin R → Fin b → Bool) |
            (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
              ∀ i j, Compatible V (L.2 j) (L.1 i)} : ℝ) ≤
          Real.exp (b * max u v * (R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * ζ * n) +
            3 * τ * n ^ 2 + ε * n ^ 2) := by
  obtain ⟨n₀, h⟩ := MarginEntropy.list_blocks hη hη1 hb hζ hτ hθ hθ1 small hℓ hε
  exact ⟨n₀, fun n hn p p1 p2 R hR V hV u v hu hv => h n hn p p1 p2 R hR V hV u v hu hv⟩

end FiniteMath.Verification.MarginEntropyBlocks
