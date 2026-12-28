module

public import Review.MarginSystemProof.Answer
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # One system of congruences, and the first precision

Paper 8, Lemmas 5.1 and 5.2. The data of Lemma 4.1 and the layout are given. The words "k = o(m)"
and "for large m" are expressed by k ≤ θm with a constant θ > 0. Since k ≥ 1 this makes m large.
An error o(nk) is written as εnk for a prescribed ε > 0. -/

noncomputable section
namespace FiniteMath.Verification.MarginSystem
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- The scale ρ = k + log m. -/
def rho (k m : ℕ) : ℝ := k + Real.log m

/-- The scale W = ⌊k (m/k)^(1/4)⌋. -/
def weight (k m : ℕ) : ℕ := ⌊(k : ℝ) * ((m : ℝ) / k) ^ (1 / 4 : ℝ)⌋₊

/-- The first precision L = ⌊log₂(m/k) / 16⌋. -/
def precision (k m : ℕ) : ℕ := ⌊Real.logb 2 ((m : ℝ) / k) / 16⌋₊

/-- The group G of a profile t, a product of the cyclic groups of orders 2^(t_l). -/
abbrev Group {r : ℕ} (t : Fin r → ℕ) := (l : Fin r) → ZMod (2 ^ t l)

/-- The order g of the group. -/
def order {r : ℕ} (t : Fin r → ℕ) : ℝ := Fintype.card (Group t)

/-- The pairing ⟨v, z⟩ = ∑ v_l z_l / 2^(t_l) in the circle of length one. -/
def pairing {r : ℕ} {t : Fin r → ℕ} (v z : Group t) : UnitAddCircle :=
  ∑ l, ZMod.toAddCircle (v l * z l)

/-- The modulus of 1 - p + p exp(2πix). -/
def K (p : ℝ) (x : UnitAddCircle) : ℝ :=
  ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * (AddCircle.toCircle x : ℂ)‖

/-- The M rows outside U. -/
abbrev Rows {m : ℕ} (U : Finset (Fin m)) := {i : Fin m // i ∉ U}

/-- An array on a set R of rows is separated on the block I. -/
def Separated {R : Type} {r : ℕ} {t : Fin r → ℕ} (I : Finset R) (S : ℝ) (v : R → Group t) : Prop :=
  ∀ z : Group t, z ≠ 0 → ∀ u : UnitAddCircle, S ≤ ∑ i ∈ I, ‖pairing (v i) z + u‖ ^ 2

/-- The number of ones in the block I differs from its mean by at most d. -/
def Window {R : Type} (p d : ℝ) (I : Finset R) (x : R → Bool) : Prop :=
  |∑ i ∈ I, (if x i then (1 : ℝ) else 0) - p * #I| ≤ d

/-- Φ(y, ω), the expectation of e(∑ y_i Y_i) on the event E and ∑ Y_i v_i = ω. -/
def Phi {R : Type} [Fintype R] {r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (R → Bool) → Prop) (v : R → Group t)
    (y : R → UnitAddCircle) (ω : Group t) : ℂ :=
  ∑ x : R → Bool, if E x ∧ ∑ i, (if x i then v i else 0) = ω then
    ((∏ i, (if x i then p else 1 - p) : ℝ) : ℂ) * AddCircle.toCircle (∑ i, if x i then y i else 0) else 0

/-- An array on M rows is good: one character bounds the transform at every y and ω. -/
def Good {R : Type} [Fintype R] {r : ℕ} {t : Fin r → ℕ} (p : ℝ) (E : (R → Bool) → Prop) (v : R → Group t) : Prop :=
  ∀ (y : R → UnitAddCircle) (ω : Group t), ∃ z : Group t,
    order t * ‖Phi p E v y ω‖ ≤ ∏ i, K p (y i + pairing (v i) z) + (Fintype.card R : ℝ) ^ (-10 : ℤ)

/-- A layout: the rows outside U other than i₀, ..., i_r form three disjoint blocks, and the last two
have ⌊ξm⌋ rows. -/
def Layout {m r : ℕ} (ξ : ℝ) (U : Finset (Fin m)) (i₀ : Fin m) (ι : Fin r ↪ Fin m)
    (I₁ I₂ I₃ : Finset (Rows U)) : Prop :=
  Disjoint I₁ I₂ ∧ Disjoint I₁ I₃ ∧ Disjoint I₂ I₃ ∧ #I₂ = ⌊ξ * m⌋₊ ∧ #I₃ = ⌊ξ * m⌋₊ ∧
    ∀ i : Rows U, i ∈ I₁ ∪ I₂ ∪ I₃ ↔ (i : Fin m) ≠ i₀ ∧ ∀ l, (i : Fin m) ≠ ι l

/-- An array: zero on the pivot rows and at i₀, and a unit vector at each i_l. -/
def IsArray {m k₁ r : ℕ} {t : Fin r → ℕ} (P : Fin k₁ ↪ Fin m) (i₀ : Fin m) (ι : Fin r ↪ Fin m)
    (v : Fin m → Group t) : Prop :=
  (∀ b, v (P b) = 0) ∧ v i₀ = 0 ∧ ∀ l, v (ι l) = Pi.single l 1

/-- The coefficients of the short relations in the two ranges of Lemma 4.1. -/
def Short {m k₁ : ℕ} (k : ℕ) (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (w : Fin k₁ → Fin m → ZMod 2) : Prop :=
  (∀ b, P b ∈ U) ∧ (∀ a b, w a (P b) = if a = b then 1 else 0) ∧
    ((k : ℝ) ≤ Real.log m → (∀ a, ∀ i ∉ U, w a i = 0) ∧ #U ≤ k₁ * weight k m) ∧
    (Real.log m < k → U = univ.map P)

/-- Reduction modulo 2^s of a rational number with odd denominator. -/
def reduce (s : ℕ) (x : ℚ) : ZMod (2 ^ s) := (x.num : ZMod (2 ^ s)) * (x.den : ZMod (2 ^ s))⁻¹

/-- The layout is suitable for V: modulo two every nonzero combination of the columns takes both
values at least ξW/12 times on I₂. -/
def Suitable {m r : ℕ} (ξ : ℝ) (k : ℕ) {U : Finset (Fin m)} (I₂ : Finset (Rows U)) (V : Fin m → Fin r → ℚ) : Prop :=
  ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2,
    ξ * weight k m / 12 ≤ #{i : Rows U | i ∈ I₂ ∧ ∑ l, ((V i l).num : ZMod 2) * z l = u}

/-- Lemma 5.1. The probability of the event S and of the equations with constant d, for a separated good
array at any profile. The constants of the short relations are q. -/
theorem system {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∃ Q₀ : ℝ, ∀ ξ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ),
    ∀ m n k k₁ r a c : ℕ, m ≤ n → 1 ≤ k → (k : ℝ) ≤ θ * m → k₁ + r = k →
      ∀ p, η ≤ p → p ≤ 1 - η → (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (w : Fin k₁ → Fin m → ZMod 2), Short k U P w →
          ∀ (i₀ : Fin m) (ι : Fin r ↪ Fin m), i₀ ∉ U → (∀ l, ι l ∉ U ∧ ι l ≠ i₀) →
            ∀ I₁ I₂ I₃ : Finset (Rows U), Layout ξ U i₀ ι I₁ I₂ I₃ →
              ∀ (t : Fin r → ℕ) (v : Fin m → Group t), IsArray P i₀ ι v →
                ∀ Q ≥ Q₀, Separated I₂ (Q * rho k m) (fun i : Rows U => v i) →
                  Good p (Window p (4 * ξ * m) I₁) (fun i : Rows U => v i) →
                    ∀ (q : Fin k₁ → ZMod 2) (d : Group t),
                      pr m n a c (fun X => (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
                        ∀ j, ∑ i, (if X i j then v i else 0) = d) ≤
                      order t ^ (1 - n : ℤ) * Real.exp (-(k₁ * n * Real.binEntropy p) + ε * (n * k)) :=
  _root_.MarginSystem.Answer.system hη hη1

/-- Lemma 5.2. At the profile (L, ..., L) the array obtained from V is separated and good if the layout
is suitable for V. -/
theorem initial {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∀ ξ > (0 : ℝ), ∀ Q : ℝ, ∃ θ > (0 : ℝ),
    ∀ m k r : ℕ, 1 ≤ k → (k : ℝ) ≤ θ * m → r ≤ k → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (U : Finset (Fin m)) (i₀ : Fin m) (ι : Fin r ↪ Fin m), i₀ ∉ U → (∀ l, ι l ∉ U ∧ ι l ≠ i₀) →
        ∀ I₁ I₂ I₃ : Finset (Rows U), Layout ξ U i₀ ι I₁ I₂ I₃ →
          ∀ V : Fin m → Fin r → ℚ, (∀ i l, Odd (V i l).den) → Suitable ξ k I₂ V →
            Separated (t := fun _ : Fin r => precision k m) I₂ (Q * rho k m)
              (fun i l => reduce (precision k m) (V i l)) ∧
            Good (t := fun _ : Fin r => precision k m) p (Window p (4 * ξ * m) I₁)
              (fun i l => reduce (precision k m) (V i l)) :=
  _root_.MarginSystem.Answer.initial hη hη1

end FiniteMath.Verification.MarginSystem
