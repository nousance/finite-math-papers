module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# The two ranges of orders and the replacement of a column

Statements of the sections "Splitting the prime factors", "Changing the columns one at a time"
and "Orders on a fixed set of primes" of The second term in the singularity probability of a
random sign matrix. Matrices have m rows and m + 1 columns.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionReplacement

open Finset Filter Matrix Topology
open scoped Classical

variable {m N : ℕ}

/-! ## Orders -/

/-- The rank over the real numbers. -/
def realRank (A : Matrix (Fin m) (Fin N) ℤ) : ℕ := (A.map ((↑) : ℤ → ℝ)).rank

/-- The least positive integer h for which every h e_i is an integer combination of the
columns of A. -/
def denominator (A : Matrix (Fin m) (Fin N) ℤ) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∀ i : Fin m, ∃ u : Fin N → ℤ, A *ᵥ u = Pi.single i (h : ℤ)}

/-- A primitive row v modulo q (its coordinates generate the residues) with vA = 0 modulo q. -/
def Witness (q : ℕ) (v : Fin m → ℤ) (A : Matrix (Fin m) (Fin N) ℤ) : Prop :=
  (∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1) ∧ ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j

/-- The orders q for large primes: single primes above exp(0.31m), and all integers between
exp(0.31m) and exp(0.62m) supported on primes above D. -/
def LargeOrder (D m q : ℕ) : Prop :=
  (q.Prime ∧ Real.exp (0.31 * m) < q) ∨
    (Real.exp (0.31 * m) ≤ q ∧ (q : ℝ) ≤ Real.exp (0.62 * m) ∧ ∀ p, p.Prime → p ∣ q → D < p)

/-- The criterion for a divisor of the denominator at full row rank. -/
theorem primitive_criterion (A : Matrix (Fin m) (Fin N) ℤ) (hA : realRank A = m) {q : ℕ}
    (hq : 0 < q) : q ∣ denominator A ↔ ∃ v, Witness q v A := by
  sorry

/-- Lemma "orders per matrix". Every finite set of eligible orders has at most exp(εm)
elements. -/
theorem orders_per_matrix {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    (∀ A : Matrix (Fin m) (Fin (m+1)) ℤ, (∀ i j, |A i j| ≤ 2) → realRank A = m →
      ∀ S : Finset ℕ, (∀ q ∈ S, LargeOrder D m q ∧ ∃ v, Witness q v A) →
        (S.card : ℝ) ≤ Real.exp (ε * m)) ∧
    ∀ A : Matrix (Fin m) (Fin m) ℤ, (∀ i j, |A i j| ≤ 2) → A.det ≠ 0 →
      ∀ S : Finset ℕ, (∀ q ∈ S, LargeOrder D m q ∧ ∃ v, Witness q v A) →
        (S.card : ℝ) ≤ Real.exp (ε * m) := by
  sorry

/-! ## Column laws -/

/-- The values of the five letters. An original letter uses 0, 1, −1 and a letter of a new law
0, 2, −2. -/
def value : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

/-- The masses of an original letter. -/
def original (ρ δ : ℝ) : Fin 5 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ), 0, 0]

/-- The letter law on 0, 2, −2 with mass p at zero. -/
def doubled (p : ℝ) : Fin 5 → ℝ := ![p, 0, 0, (1-p)/2, (1-p)/2]

/-- The law of m independent copies of a letter. -/
def product (l : Fin 5 → ℝ) (y : Fin m → Fin 5) : ℝ := ∏ i, l (y i)

/-- An admissible sequence of column laws: bounded pointwise by 1 + o(1) times a product of m
copies of one letter law on 0, 2, −2 with mass between 0.70 and 0.95 at zero. -/
def Admissible (ν : ∀ m : ℕ, (Fin m → Fin 5) → ℝ) : Prop :=
  (∀ m, (∀ y, 0 ≤ ν m y) ∧ ∑ y, ν m y = 1) ∧
  ∃ p c : ℕ → ℝ, (∀ m, 0.70 ≤ p m ∧ p m ≤ 0.95) ∧ Tendsto c atTop (𝓝 1) ∧
    ∀ m y, ν m y ≤ c m * product (doubled (p m)) y

/-- The probability of an event for one column. -/
def chance (w : (Fin m → Fin 5) → ℝ) (E : (Fin m → Fin 5) → Prop) : ℝ :=
  ∑ y, if E y then w y else 0

/-- The probability of an event for m + 1 independent columns with laws w j. -/
def probability (w : Fin (m+1) → (Fin m → Fin 5) → ℝ)
    (E : Matrix (Fin m) (Fin (m+1)) ℤ → Prop) : ℝ :=
  ∑ x : Fin (m+1) → Fin m → Fin 5, if E (of fun i j => value (x j i)) then ∏ j, w j (x j) else 0

/-- Every rational relation between the columns uses more than L of them. An integral multiple
of a rational relation is integral. -/
def NoShort (L : ℕ) (A : Matrix (Fin m) (Fin N) ℤ) : Prop :=
  ∀ u : Fin N → ℤ, u ≠ 0 → A *ᵥ u = 0 → L < (univ.filter fun j => u j ≠ 0).card

/-- Column j lies in the span of the others both over the rationals and modulo q. -/
def Removable (q : ℕ) (A : Matrix (Fin m) (Fin N) ℤ) (j : Fin N) : Prop :=
  (∃ u : Fin N → ℚ, u j = 0 ∧ ∀ i, ∑ k, u k * (A i k : ℚ) = A i j) ∧
  ∃ u : Fin N → ℤ, u j = 0 ∧ ∀ i, (q : ℤ) ∣ ∑ k, u k * A i k - A i j

/-- Lemma "removing a column". Each column of the mixed matrix is original (none) or has a law
of the list. The constants L and D precede the list. -/
theorem removing_a_column {ε : ℝ} (hε : 0 < ε) : ∃ L D₀ : ℕ, ∀ D ≥ D₀, ∀ (K : ℕ)
    (ν : Fin K → ∀ m : ℕ, (Fin m → Fin 5) → ℝ), (∀ k, Admissible (ν k)) →
    ∃ w > 0, ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      ∀ kind : Fin (m+1) → Option (Fin K),
        probability (m := m) (fun j => (kind j).elim (product (original ρ δ)) fun k => ν k m)
          (fun A => realRank A = m ∧ NoShort L A ∧ ∃ q, LargeOrder D m q ∧ (∃ v, Witness q v A) ∧
            ε * m < ((univ.filter fun j => ¬ Removable q A j).card : ℝ)) ≤ Real.exp (-(2*m)) := by
  sorry

/-- The constant C = log(4/3) + 10⁻¹¹. -/
def cost : ℝ := Real.log (4/3) + 1/10^11

/-- Lemma "choosing a new law", with d = 10⁻¹¹. -/
theorem choosing_a_law : ∃ (K : ℕ) (ν : Fin K → ∀ m : ℕ, (Fin m → Fin 5) → ℝ),
    (∀ k, Admissible (ν k)) ∧ ∃ w > 0, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ m : ℕ in atTop,
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      probability (m := m) (fun _ => product (original ρ δ)) (fun A => realRank A = m ∧
        ¬ ∀ q, LargeOrder D m q → ∀ v, Witness q v A → ∀ α : ℝ, 0 ≤ α → α ≤ cost →
          Real.exp (-(α*m)) ≤
            chance (product (original ρ δ)) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) →
          chance (product (original ρ δ)) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) ≤
            1.0001 * Real.exp (-(α*m)) →
          ∃ k, Real.exp (0.293 - α) *
              chance (product (original ρ δ)) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) ≤
            chance (ν k m) (fun y => (q:ℤ) ∣ ∑ i, v i * value (y i)) ∧
            ∀ y, ν k m y ≤ Real.exp (-(α*m)) * Real.exp (-(1/10^11 * m))) ≤
        Real.exp (-(2*m)) := by
  sorry

/-! ## The two ranges -/

/-- The large primes: an eligible order of the list has upper base at most exp(−C). -/
theorem large_orders : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ w > 0, ∀ η > 0, ∀ᶠ m : ℕ in atTop,
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      probability (m := m) (fun _ => product (original ρ δ)) (fun A => realRank A = m ∧
        ∃ q, LargeOrder D m q ∧ ∃ v, Witness q v A) ≤ Real.exp (-((cost - η) * m)) := by
  sorry

/-- The proposition on orders on a fixed set of primes. The upper base is below exp(−C). -/
theorem fixed_primes : ∃ c > cost, ∀ D ≥ 2, ∃ w > 0, ∀ᶠ m : ℕ in atTop,
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      probability (m := m) (fun _ => product (original ρ δ)) (fun A => realRank A = m ∧
        ∃ h, h ∣ denominator A ∧ (∀ p, p.Prime → p ∣ h → p ≤ D) ∧
          Real.exp (0.31 * m) ≤ h ∧ (h : ℝ) ≤ D * Real.exp (0.31 * m)) ≤ Real.exp (-(c * m)) := by
  sorry

end FiniteMath.Verification.ExpansionReplacement
end
