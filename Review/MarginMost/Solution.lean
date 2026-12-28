module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Field.ZMod
public import Review.MarginGoodProof.MostAnswer

@[expose] public section

/-! # Most separated arrays are good

Paper 8, Lemma 6.1. The rows are the M rows outside U. Of these r + 1 are fixed (the
rows i₀, ..., i_r of the paper, whose entries are prescribed), and the others form
three blocks I₁, I₂, I₃ of sizes M - r - 1 - 2h, h, h with h = ⌊ξm⌋. The rows of
U do not enter in the two properties, so an array is counted here on the M rows
only, and all arrays number g^(M-r-1). The words "k = o(m)", "M = (1 - o(1)) m" and "m large" are
expressed with θ and m₀, which depend on η, δ, ξ, D₀ and Q only. -/

noncomputable section
namespace FiniteMath.Verification.MarginMost
open Finset
open scoped Classical

/-- The product of the cyclic groups of orders 2^(t_l). -/
abbrev Group {r : ℕ} (t : Fin r → ℕ) := (l : Fin r) → ZMod (2 ^ t l)

/-- The order of the group. -/
def order {r : ℕ} (t : Fin r → ℕ) : ℝ := Fintype.card (Group t)

/-- The pairing ⟨v, z⟩ = ∑ v_l z_l / 2^(t_l) in the circle of length one. -/
def pairing {r : ℕ} {t : Fin r → ℕ} (v z : Group t) : UnitAddCircle :=
  ∑ l, ZMod.toAddCircle (v l * z l)

/-- The modulus of 1 - p + p exp(2πix). -/
def K (p : ℝ) (x : UnitAddCircle) : ℝ :=
  ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * (AddCircle.toCircle x : ℂ)‖

/-- The scale ρ = k + log m. -/
def rho (k m : ℕ) : ℝ := k + Real.log m

/-- An array is separated on the block I. -/
def Separated {M r : ℕ} {t : Fin r → ℕ} (I : Finset (Fin M)) (S : ℝ) (v : Fin M → Group t) : Prop :=
  ∀ z : Group t, z ≠ 0 → ∀ u : UnitAddCircle, S ≤ ∑ i ∈ I, ‖pairing (v i) z + u‖ ^ 2

/-- The number of ones in the block I differs from its mean by at most d. -/
def Window {M : ℕ} (p d : ℝ) (I : Finset (Fin M)) (x : Fin M → Bool) : Prop :=
  |∑ i ∈ I, (if x i then (1 : ℝ) else 0) - p * #I| ≤ d

/-- Φ(y, ω), the expectation of e(∑ y_i Y_i) on the event E and ∑ Y_i v_i = ω. -/
def Phi {M r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (Fin M → Bool) → Prop) (v : Fin M → Group t)
    (y : Fin M → UnitAddCircle) (ω : Group t) : ℂ :=
  ∑ x : Fin M → Bool, if E x ∧ ∑ i, (if x i then v i else 0) = ω then
    ((∏ i, (if x i then p else 1 - p) : ℝ) : ℂ) * AddCircle.toCircle (∑ i, if x i then y i else 0) else 0

/-- An array is good: one character bounds the transform at every y and ω. -/
def Good {M r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (Fin M → Bool) → Prop) (v : Fin M → Group t) : Prop :=
  ∀ (y : Fin M → UnitAddCircle) (ω : Group t), ∃ z : Group t,
    order t * ‖Phi p E v y ω‖ ≤ ∏ i, K p (y i + pairing (v i) z) + (M : ℝ) ^ (-10 : ℤ)

/-- Lemma 6.1. The constant ξ₀ is the one of the bound for the atoms of the first block. -/
theorem most {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ ξ₀ > (0 : ℝ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∀ D₀ > (0 : ℝ), ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ θ > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ m M k r : ℕ, m₀ ≤ m → 1 ≤ k → (k : ℝ) ≤ θ * m → r ≤ k → M ≤ m → (1 - θ) * m ≤ M →
        ∀ p, η ≤ p → p ≤ 1 - η → ∀ t : Fin r → ℕ,
          Real.log (order t) ≤ (1 - δ) * m * Real.binEntropy p →
            ∀ I₁ I₂ I₃ : Finset (Fin M), Disjoint I₁ I₂ → Disjoint I₁ I₃ → Disjoint I₂ I₃ →
              #I₂ = ⌊ξ * m⌋₊ → #I₃ = ⌊ξ * m⌋₊ → #I₁ + #I₂ + #I₃ + (r + 1) = M →
                ∀ v₀ : Fin M → Group t,
                  (#{v : Fin M → Group t | (∀ i, i ∉ I₁ → i ∉ I₂ → i ∉ I₃ → v i = v₀ i) ∧
                    Separated I₂ (Q * rho k m) v ∧ ¬ Good p (Window p (4 * ξ * m) I₁) v} : ℝ) ≤
                  Real.exp (-(D₀ * m * rho k m)) * order t ^ (M - (r + 1)) := by
  exact MarginGood.most_answer hη hη1 hδ hδ1

end FiniteMath.Verification.MarginMost

#print axioms FiniteMath.Verification.MarginMost.most
