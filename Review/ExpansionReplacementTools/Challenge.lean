module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Tests modulo primes, small orders and Fourier sums

The auxiliary statements of The second term in the singularity probability of a random sign
matrix: the rectangular test, the growth of a ball of frequencies, the estimates at small orders
and the moment estimate under the uniform counting measure.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionReplacementTools

open Finset Filter Matrix
open scoped Classical Pointwise

variable {m M N : ℕ}

/-! ## Letters -/

/-- The values of the five letters. An original letter uses 0, 1, −1 and a letter of a new law
0, 2, −2. -/
def value : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

/-- The masses of an original letter. -/
def original (ρ δ : ℝ) : Fin 5 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ), 0, 0]

/-- The letter law on 0, 2, −2 with mass p at zero. -/
def doubled (p : ℝ) : Fin 5 → ℝ := ![p, 0, 0, (1-p)/2, (1-p)/2]

/-- A probability vector. -/
def IsLaw (l : Fin 5 → ℝ) : Prop := (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1

/-- The distance to the nearest integer. -/
def distance (x : ℝ) : ℝ := |x - round x|

/-- The mean of exp(2πitZ) for a letter Z. -/
def transform (l : Fin 5 → ℝ) (t : ℝ) : ℂ :=
  ∑ a, (l a : ℂ) * Complex.exp (((2 * Real.pi * (t * value a) : ℝ) : ℂ) * Complex.I)

/-- The bound on the transform of one letter. -/
def Decay (a : ℝ) (l : Fin 5 → ℝ) : Prop :=
  ∀ t : ℝ, ‖transform l t‖ ≤ Real.exp (-(a * distance (2*t) ^ 2))

/-- Original and new letters satisfy the bound with a common constant. -/
theorem one_letter : ∃ a > 0, (∃ w > 0, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    Decay a (original ρ δ)) ∧ ∀ p, 0.70 ≤ p → p ≤ 0.95 → Decay a (doubled p) := by
  sorry

/-! ## Matrices with independent entries -/

/-- The integer matrix with the listed rows. -/
def matrix (B : Fin M → Fin N → Fin 5) : Matrix (Fin M) (Fin N) ℤ := of fun i j => value (B i j)

/-- The probability of an event for independent entries with laws l i j. -/
def probability (l : Fin M → Fin N → Fin 5 → ℝ) (E : (Fin M → Fin N → Fin 5) → Prop) : ℝ :=
  ∑ B, if E B then ∏ i, ∏ j, l i j (B i j) else 0

/-- Every rational relation between the columns uses more than L of them. An integral multiple
of a rational relation is integral. -/
def NoShort (L : ℕ) (A : Matrix (Fin M) (Fin N) ℤ) : Prop :=
  ∀ u : Fin N → ℤ, u ≠ 0 → A *ᵥ u = 0 → L < (univ.filter fun j => u j ≠ 0).card

/-- The columns in S are dependent over the rationals or modulo some prime above D. -/
def Dependent (D : ℕ) (A : Matrix (Fin M) (Fin N) ℤ) (S : Finset (Fin N)) : Prop :=
  (∃ u : Fin N → ℤ, u ≠ 0 ∧ (∀ j ∉ S, u j = 0) ∧ A *ᵥ u = 0) ∨
  ∃ p : ℕ, p.Prime ∧ D < p ∧ ∃ u : Fin N → ℤ, (∃ j, ¬ (p : ℤ) ∣ u j) ∧ (∀ j ∉ S, u j = 0) ∧
    ∀ i, (p : ℤ) ∣ (A *ᵥ u) i

/-- Lemma "rectangular test". Height and width differ from m by at most J. -/
theorem rectangular_test {a ξ A₀ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hξ' : ξ < 1) (hA : 0 < A₀) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ J : ℕ, ∀ᶠ m : ℕ in atTop, ∀ M N : ℕ,
      M ≤ m+J → m ≤ M+J → N ≤ m+J → m ≤ N+J → ∀ l : Fin M → Fin N → Fin 5 → ℝ,
        (∀ i j, IsLaw (l i j)) → (∀ i j, Decay a (l i j)) →
          probability l (fun B => NoShort L (matrix B) ∧
            ∃ S : Finset (Fin N), (S.card : ℝ) ≤ (1-ξ) * m ∧ Dependent D (matrix B) S) ≤
          Real.exp (-(A₀ * m)) := by
  sorry

/-! ## Small orders -/

/-- A squarefree order Q with 1 < Q ≤ X and all primes above D. -/
def SmallOrder (D : ℕ) (X : ℝ) (Q : ℕ) : Prop :=
  Squarefree Q ∧ 1 < Q ∧ (Q : ℝ) ≤ X ∧ ∀ p, p.Prime → p ∣ Q → D < p

/-- A primitive column w modulo Q (its coordinates generate the residues) with Aw = 0 modulo Q. -/
def RightRelation (Q : ℕ) (w : Fin N → ℤ) (A : Matrix (Fin M) (Fin N) ℤ) : Prop :=
  (∃ c : Fin N → ℤ, (Q : ℤ) ∣ (∑ j, w j * c j) - 1) ∧ ∀ i, (Q : ℤ) ∣ (A *ᵥ w) i

/-- The probability that one row with letter laws l passes the test w modulo Q. -/
def passes (l : Fin N → Fin 5 → ℝ) (Q : ℕ) (w : Fin N → ℤ) : ℝ :=
  ∑ y : Fin N → Fin 5, if (Q : ℤ) ∣ ∑ j, w j * value (y j) then ∏ j, l j (y j) else 0

/-- The estimate at small orders and the bound 16/Q before it. The rows are independent copies
of one row whose letters satisfy the bound with constant a. The constants may be changed
afterwards: b can be decreased, L and D increased. -/
theorem small_orders {a : ℝ} (ha : 0 < a) : ∃ τ > 0, ∃ b₀ > 0, 2 * b₀ < a * τ ∧
    ∃ L₀ D₀ : ℕ, ∀ L ≥ L₀, ∀ D ≥ D₀, ∀ b, 0 < b → b ≤ b₀ → ∀ᶠ m : ℕ in atTop,
      ∀ l : Fin (m+1) → Fin 5 → ℝ, (∀ j, IsLaw (l j)) → (∀ j, Decay a (l j)) →
        probability (fun _ : Fin m => l) (fun B => NoShort L (matrix B) ∧
          ∃ Q, SmallOrder D (Real.exp (b * m)) Q ∧ ∃ w, RightRelation Q w (matrix B) ∧
            ∑ j, distance (2 * w j / Q) ^ 2 < τ * m) ≤ Real.exp (-(4 * m)) ∧
        probability (fun _ : Fin m => l) (fun B => NoShort L (matrix B) ∧
          ∃ Q, SmallOrder D (Real.exp (b * m)) Q ∧ ∃ w, RightRelation Q w (matrix B) ∧
            16 / Q < passes l Q w) ≤ Real.exp (-(6 * m)) := by
  sorry

/-! ## The moment estimate -/

/-- The function f of the moment estimate. -/
def bound (t : ℝ) : ℝ := Real.sqrt (1 - 0.98 * Real.sin (Real.pi * t) ^ 2)

/-- The moment estimate, for every m and q. Vectors modulo q are given by representatives. The
order of g modulo q is q / gcd(q, g). -/
theorem moment_estimate {A₁ : ℝ} (hA : 0 < A₁) : ∃ K : ℕ, ∃ b₁ > 0, ∀ m q : ℕ, 0 < q →
    (q : ℝ) ≤ Real.exp (0.32 * m) →
      (((Fintype.piFinset fun _ : Fin m => range q).filter fun v => ¬ ∀ I : Finset (Fin m),
        0.99 * (m : ℝ) ≤ I.card → ∑ g ∈ range q with K < q / q.gcd g,
          ∏ i ∈ I, bound (g * v i / q) ≤ Real.exp (-(b₁ * m))).card : ℝ) ≤
        Real.exp (-(A₁ * m)) * (q : ℝ) ^ m := by
  sorry

/-! ## Growth of a ball of frequencies -/

/-- A sumset without a coset of a nontrivial subgroup. -/
theorem sumset {G : Type} [AddCommGroup G] (S T : Finset G) (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ H : AddSubgroup G, H ≠ ⊥ → ∀ x : G, ∃ y ∈ H, x + y ∉ S + T) :
    S.card + T.card ≤ (S + T).card + 1 := by
  sorry

/-- The function B(h). -/
def energy (q : ℕ) (v : Fin m → ℤ) (h : ℕ) : ℝ :=
  ∑ i, Real.sin (2 * Real.pi * h * v i / q) ^ 2

/-- The sum M(s) over the ball of radius R = 10⁻⁸m, with b = 0.499. -/
def ballSum (q : ℕ) (v : Fin m → ℤ) (s : ℝ) : ℝ :=
  ∑ h ∈ range q with energy q v h ≤ 1/10^8 * m, Real.exp (-(s * 0.499 * energy q v h))

/-- The lemma on the growth of the ball, uniformly in q, v and z. The row v has more than m/2
nonzero coordinates modulo every prime factor of q, all primes being odd, and M(1) is at least
0.999 exp((0.31 − C)m) with C = log(4/3) + 10⁻¹¹. -/
theorem ball_growth {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ m : ℕ in atTop, ∀ (q : ℕ) (v : Fin m → ℤ), 0 < q →
    (∀ p, p.Prime → p ∣ q → 2 < p ∧ (m : ℝ)/2 < (univ.filter fun i => ¬ (p : ℤ) ∣ v i).card) →
    0.999 * Real.exp ((0.31 - (Real.log (4/3) + 1/10^11)) * m) ≤ ballSum q v 1 →
    ∀ z, 0 < z → z < 1 →
      (1 - κ) * (if z ≤ 1/4 then 2 else 2 ^ ((1-z)/3)) * ballSum q v 1 ≤ ballSum q v z := by
  sorry

end FiniteMath.Verification.ExpansionReplacementTools
end
