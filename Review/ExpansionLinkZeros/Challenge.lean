module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Signed triples against two signed pairs

The entries are independent. An entry is zero with probability `ρ`, and it is `1` or `-1` with
probabilities `(1-ρ)(1/2+δ)` and `(1-ρ)(1/2-δ)`. All ranks are over the reals. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkZeros

open Filter Finset Topology
open scoped Classical Matrix

abbrev Draw (n : ℕ) := Fin n → Fin n → Fin 3
abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def board (x : Draw n) : Board n := Matrix.of fun i j => ![0,1,-1] (x i j)

def probability (ρ δ : ℝ) (E : Board n → Prop) : ℝ :=
  ∑ x : Draw n, if E (board x) then ∏ i, ∏ j, ![ρ,(1-ρ)*(1/2+δ),(1-ρ)*(1/2-δ)] (x i j) else 0

/-- Row `j` is row `i` if `s` is true, and its negative otherwise. -/
def Copy (A : Board n) (i j : Fin n) (s : Bool) : Prop := ∀ l, A j l = (if s then 1 else -1) * A i l

/-- Three labels in increasing order, with the two relative signs. -/
def TripleAt (e : Fin 3 ↪o Fin n) (s t : Bool) (A : Board n) : Prop :=
  Copy A (e 0) (e 1) s ∧ Copy A (e 0) (e 2) t

/-- The three ways to split four labels into two pairs. -/
def split : Fin 3 → Fin 4 → Fin 4 := ![![0,1,2,3], ![0,2,1,3], ![0,3,1,2]]

def PairsAt (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool) (A : Board n) : Prop :=
  Copy A (e (split i 0)) (e (split i 1)) s ∧ Copy A (e (split i 2)) (e (split i 3)) t

/-- Some three rows or some three columns agree up to sign. -/
def HasTriple (A : Board n) : Prop := (∃ e s t, TripleAt e s t A) ∨ ∃ e s t, TripleAt e s t Aᵀ

/-- Two disjoint pairs of rows or two disjoint pairs of columns agree up to sign. -/
def HasPairs (A : Board n) : Prop := (∃ e i s t, PairsAt e i s t A) ∨ ∃ e i s t, PairsAt e i s t Aᵀ

/-- Deficiency exactly two, or at least two. -/
def Deficient (point : Bool) (A : Board n) : Prop :=
  if point then A.rank + 2 = n else A.rank + 2 ≤ n

/-- The masses of one column on a block: two equal labels, two opposite labels, three equal
labels, and three labels with one sign different from the other two. -/
def equalPair (ρ δ : ℝ) : ℝ := ρ^2 + ((1-ρ)*(1/2+δ))^2 + ((1-ρ)*(1/2-δ))^2
def oppositePair (ρ δ : ℝ) : ℝ := ρ^2 + 2*((1-ρ)*(1/2+δ))*((1-ρ)*(1/2-δ))
def constantTriple (ρ δ : ℝ) : ℝ := ρ^3 + ((1-ρ)*(1/2+δ))^3 + ((1-ρ)*(1/2-δ))^3
def mixedTriple (ρ δ : ℝ) : ℝ :=
  ρ^3 + ((1-ρ)*(1/2+δ))*((1-ρ)*(1/2-δ))*((1-ρ)*(1/2+δ) + (1-ρ)*(1/2-δ))

def P (n : ℕ) (ρ δ : ℝ) : ℝ := 6 * (n.choose 4 : ℝ) * (equalPair ρ δ ^ n + oppositePair ρ δ ^ n)^2
def T (n : ℕ) (ρ δ : ℝ) : ℝ :=
  2 * (n.choose 3 : ℝ) * (constantTriple ρ δ ^ n + 3 * mixedTriple ρ δ ^ n)

/-- The four relative signs of a triple: one is constant and three are mixed. The two pairs of a
matching contribute independent factors. -/
theorem pattern_chances (n : ℕ) (ρ δ : ℝ) :
    (∀ (e : Fin 3 ↪o Fin n) (s t : Bool), probability ρ δ (TripleAt e s t) =
      if s ∧ t then constantTriple ρ δ ^ n else mixedTriple ρ δ ^ n) ∧
    (∀ (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool), probability ρ δ (PairsAt e i s t) =
      (if s then equalPair ρ δ else oppositePair ρ δ)^n *
        (if t then equalPair ρ δ else oppositePair ρ δ)^n) := by
  sorry

/-- The sums over supports, signs and both sides are `T` and `P` exactly. -/
theorem expected_counts (n : ℕ) (ρ δ : ℝ) :
    (∑ e : Fin 3 ↪o Fin n, ∑ s, ∑ t, (probability ρ δ (TripleAt e s t) +
      probability ρ δ fun A => TripleAt e s t Aᵀ)) = T n ρ δ ∧
    (∑ e : Fin 4 ↪o Fin n, ∑ i, ∑ s, ∑ t, (probability ρ δ (PairsAt e i s t) +
      probability ρ δ fun A => PairsAt e i s t Aᵀ)) = P n ρ δ := by
  sorry

/-- The four normalized masses, with `λ = 4, -4, 12, -4`. -/
theorem normalized_masses (ρ δ : ℝ) :
    2 * equalPair ρ δ = 2*ρ^2 + (1-ρ)^2*(1 + 4*δ^2) ∧
    2 * oppositePair ρ δ = 2*ρ^2 + (1-ρ)^2*(1 + (-4)*δ^2) ∧
    2^2 * constantTriple ρ δ = 2^2*ρ^3 + (1-ρ)^3*(1 + 12*δ^2) ∧
    2^2 * mixedTriple ρ δ = 2^2*ρ^3 + (1-ρ)^3*(1 + (-4)*δ^2) := by
  sorry

/-- The scaled counts in the window. -/
theorem window_counts {ρ δ : ℕ → ℝ} {y t : ℝ}
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    let q := Real.exp (-y)
    Tendsto (fun n => (4:ℝ)^n * P n (ρ n) (δ n)) atTop (𝓝 (q^4 * Real.cosh (4*t)^2)) ∧
    Tendsto (fun n => (4:ℝ)^n * T n (ρ n) (δ n)) atTop
      (𝓝 (q^3 / 3 * (Real.exp (12*t) + 3 * Real.exp (-4*t)))) := by
  sorry

/-- The whole estimate with one error base, including the two events together. -/
theorem window_errors (L : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ L → ∀ point : Bool,
      |probability ρ δ (Deficient (n := n) point) - (P n ρ δ + T n ρ δ)| ≤ γ^n ∧
      |probability ρ δ (fun A : Board n => Deficient point A ∧ HasPairs A) - P n ρ δ| ≤ γ^n ∧
      |probability ρ δ (fun A : Board n => Deficient point A ∧ HasTriple A) - T n ρ δ| ≤ γ^n ∧
      probability ρ δ (fun A : Board n => Deficient point A ∧ HasPairs A ∧ HasTriple A) ≤ γ^n := by
  sorry

/-- The opening example: zeros with probability `(log n)/n` and otherwise fair signs. The triple
has the limiting share `4/7` and the two pairs have `3/7`. -/
theorem opening_shares (point : Bool) :
    Tendsto (fun n : ℕ =>
      probability (Real.log n / n) 0 (fun A : Board n => Deficient point A ∧ HasTriple A) /
        probability (Real.log n / n) 0 (Deficient (n := n) point)) atTop (𝓝 (4/7)) ∧
    Tendsto (fun n : ℕ =>
      probability (Real.log n / n) 0 (fun A : Board n => Deficient point A ∧ HasPairs A) /
        probability (Real.log n / n) 0 (Deficient (n := n) point)) atTop (𝓝 (3/7)) := by
  sorry

/-- Without zeros and with fair signs the more numerous kind wins: two pairs occur with
conditional probability tending to one, and a triple with probability tending to zero. -/
theorem fair_shares (point : Bool) :
    Tendsto (fun n : ℕ =>
      probability 0 0 (fun A : Board n => Deficient point A ∧ HasTriple A) /
        probability 0 0 (Deficient (n := n) point)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      probability 0 0 (fun A : Board n => Deficient point A ∧ HasPairs A) /
        probability 0 0 (Deficient (n := n) point)) atTop (𝓝 1) := by
  sorry

end FiniteMath.Verification.ExpansionLinkZeros
end
