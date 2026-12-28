module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Three steps of the proofs in Paper 4

The net in display (7.1), Lemma 5 for blocks of every bounded shape, and display (10.1)
for a prescribed target space. The entries are independent with values 0, +1 and −1 of
masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionSteps

open Filter Finset
open scoped Classical

variable {m n : ℕ}

/-- The values of the three letters. -/
def value : Fin 3 → ℝ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The scalar product of x with a word. -/
def linear (x : Fin n → ℝ) (y : Fin n → Fin 3) : ℝ := ∑ i, x i * value (y i)

/-- The probability that the scalar product of x with an independent word equals z. -/
def atom (ρ δ : ℝ) (x : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ y : Fin n → Fin 3, if linear x y = z then ∏ i, entry ρ δ (y i) else 0

/-- The Euclidean norm. -/
def norm2 (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The number of nonzero coordinates. -/
def support (x : Fin n → ℝ) : ℕ := (univ.filter fun i => x i ≠ 0).card

/-- A unit vector farther than ν from every vector with at most αn nonzero coordinates. -/
def Incompressible (α ν : ℝ) (x : Fin n → ℝ) : Prop :=
  norm2 x = 1 ∧ ∀ y : Fin n → ℝ, (support y : ℝ) ≤ α * n → ν < norm2 (x - y)

/-! ## The net -/

/-- The largest mass of a closed interval of radius r under the scalar product of x with a
word of zero density ρ and equiprobable signs. -/
def concentration (ρ : ℝ) (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ⨆ z : ℝ, ∑ y : Fin n → Fin 3, if |linear x y - z| ≤ r then ∏ i, entry ρ 0 (y i) else 0

/-- The threshold τ(x). -/
def threshold (ρ L : ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ r ≤ 1 ∧ L * r < concentration ρ x r}

/-- The incompressible unit vectors with threshold between r/2 and r. -/
def Level (ρ L α ν r : ℝ) (x : Fin n → ℝ) : Prop :=
  Incompressible α ν x ∧ r/2 ≤ threshold ρ L x ∧ threshold ρ L x ≤ r

/-- Display (7.1), with the bound on the threshold before it. The window for ρ and the
constants L and C are fixed before the saving A. The onset in n may depend on A. -/
theorem net {α ν g : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hg : 1/2 < g) :
    ∃ w L C : ℝ, 0 < w ∧ 1 ≤ L ∧ 0 < C ∧ ∀ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ w →
        (∀ x : Fin n → ℝ, Incompressible α ν x → threshold ρ L x ≤ ν / Real.sqrt n) ∧
        ∀ r : ℝ, g^n ≤ r → r ≤ ν / Real.sqrt n →
          ∃ S : Finset (Fin n → ℝ), (∀ x ∈ S, Level ρ L α ν r x) ∧
            (∀ x, Level ρ L α ν r x → ∃ x' ∈ S, norm2 (x - x') ≤ 4 * r) ∧
            (S.card : ℝ) ≤ Real.exp (-(A*n)) * (C / r)^n := by
  sorry

/-! ## Lemma 5 for every bounded shape -/

/-- The probability of an event on m rows of length n. -/
def rowProbability (ρ δ : ℝ) (E : (Fin m → Fin n → Fin 3) → Prop) : ℝ :=
  ∑ W, if E W then ∏ i, ∏ j, entry ρ δ (W i j) else 0

/-- Lemma 5. The numbers of rows and columns differ by at most j, in either direction.
The window for ρ precedes the bound on nδ², the shape, the dimension of V and the base. -/
theorem prescribed {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ ∀ (T : ℝ) (j k : ℕ) (ξ : ℝ), 0 < ξ → ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, m ≤ n+j → n ≤ m+j → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → n*δ^2 ≤ T →
        ∀ V : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ V ≤ k →
          rowProbability (m := m) (n := n) ρ δ (fun W => ∃ x : Fin n → ℝ,
            Incompressible α ν x ∧ (fun i => linear x (W i)) ∈ V ∧
              ∃ z, (1/2+η)^n < atom ρ δ x z) ≤ ξ^n := by
  sorry

/-! ## Display (10.1) -/

/-- The probability of an event on a block with R rows and N columns. The sample lists
the columns. -/
def probability (R N : ℕ) (ρ δ : ℝ) (E : (Fin N → Fin R → Fin 3) → Prop) : ℝ :=
  ∑ X, if E X then ∏ j, ∏ i, entry ρ δ (X j i) else 0

/-- Display (10.1) for a prescribed space V. The support bound s is chosen before β,
before the bound J on the shifts of the dimensions and on dim V, and before V. -/
theorem long_relations (T ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ s : ℕ, ∀ β : ℝ, 1/2 < β → β < 1 → ∃ w : ℝ, 0 < w ∧ ∀ J : ℕ, ∀ᶠ t : ℕ in atTop,
      ∀ R N : ℕ, R ≤ t+J → t ≤ R+J → N ≤ t+J → t ≤ N+J →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → t*δ^2 ≤ T →
        ∀ V : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ V ≤ J →
          probability R N ρ δ (fun X => ∃ x : Fin R → ℝ, s < support x ∧
            (fun j => linear x (X j)) ∈ V ∧ ∃ z, β^t < atom ρ δ x z) ≤ ζ^t := by
  sorry

end FiniteMath.Verification.ExpansionSteps
end
