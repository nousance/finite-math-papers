module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Profile

open Filter Finset Module Real Topology Asymptotics
open scoped Classical

/-! # The three transitions with bounded sign bias

There are n columns and n − j rows. A subspace W is the allowed space
of one column. Each family below is a finite set of distinct labelled
subspaces, retaining every orientation. The parameter d is the specified
corank, and the threshold for one column of fair signs is 2^(-(d+1)).
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def letters (y : Fin m → Fin 3) : Fin m → ℝ := fun i => ![(0:ℝ),1,-1] (y i)

def gridSpaces {α : Type} [Fintype α] (v : α → Fin m → ℝ) : Finset (Space m) :=
  (univ : Finset (Finset α)).image fun S : Finset α => Submodule.span ℝ (v '' (S : Set α))

def accepted (W : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun y => signs y ∈ W

def signSpan (W : Space m) : Space m :=
  Submodule.span ℝ (signs '' (accepted W : Set (Fin m → Bool)))

def fair (W : Space m) : ℝ := ((accepted W).card : ℝ) / 2^m

def active (W : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ W

/-- The forced-zero sign is ignored, counting each such word twice. -/
def gain (W : Space m) : ℝ :=
  ∑ i ∈ active W, (((univ : Finset (Fin m → Bool)).filter fun y =>
    Function.update (signs y) i 0 ∈ W).card : ℝ) / (accepted W).card

/-- Four times the conditional sum of pair correlations. -/
def sigma (W : Space m) : ℝ :=
  4 * (∑ y ∈ accepted W, ∑ i ∈ active W, ∑ j ∈ active W with i < j,
    signs y i * signs y j) / (accepted W).card

def cutoff (d : ℕ) : ℝ := (1/2:ℝ)^(d+1)

def strict (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun W => finrank ℝ W + d = m ∧ cutoff d < fair W

def spanned (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun W => finrank ℝ W + d = m ∧ fair W = cutoff d

def largest (m d : ℕ) : Finset (Space m) :=
  (spanned m d).filter fun W => (active W).card = 2*d+4

def middle (m d : ℕ) : Finset (Space m) :=
  (spanned m d).filter fun W => (active W).card = 2*d+3 ∧ gain W = 3/2

/-- At maximal gain the additional ternary words extend the sign span. -/
def marked (m d : ℕ) : Finset (Space m) :=
  (gridSpaces letters).filter fun W =>
    finrank ℝ W + d = m ∧ fair W = cutoff d ∧ signSpan W ≠ W ∧ gain W = 2

def markedAt (m d s : ℕ) : Finset (Space m) :=
  (marked m d).filter fun W => (active W).card = s

def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (W : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if letters y ∈ W then ∏ i, entry ρ δ (y i) else 0

def contribution (I : Finset (Space m)) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ W ∈ I, mass (ρ n) (δ n) W ^ n

/-- The three actual leading contributions and the last split by support. -/
def L (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (largest (n-j) d) ρ δ n
def U (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (middle (n-j) d) ρ δ n
def V (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (marked (n-j) d) ρ δ n
def piece (d j s : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (markedAt (n-j) d s) ρ δ n

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => letters (x j) i
    if P M.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- Divide the rank probability by two for a square, then subtract all
strict contributions on the principal side. True selects corank at
least d and false selects corank exactly d. -/
def R (tail : Bool) (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  rankProbability (n-j) n (ρ n) (δ n)
      (fun k => if tail then k+d ≤ n-j else k+d = n-j) / (if j = 0 then 2 else 1) -
    contribution (strict (n-j) d) ρ δ n

def logarithmic (ρ δ : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 ≤ ρ n) ∧ (∃ M : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ M*log n) ∧
    (∃ T : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ)*δ n^2 ≤ T)

def offset (r : ℝ) (ρ : ℕ → ℝ) (n : ℕ) : ℝ := (n:ℝ)*ρ n - r * log n

/-- A bounded displacement is equivalent to comparability by fixed
factors. Displacements tending to either infinity characterize strict
dominance in the corresponding direction. -/
def transition (F G z : ℕ → ℝ) : Prop :=
  (G =o[atTop] F ↔ Tendsto z atTop atBot) ∧
  (F =Θ[atTop] G ↔ z =O[atTop] (fun _ => (1:ℝ))) ∧
  (F =o[atTop] G ↔ Tendsto z atTop atTop)

/-- For a fixed set of active labels the orientation sum is taken
after exponentiation. The factorial accounts for placement. -/
def amplitude (I : Finset (Space m)) (ξ : ℝ) : ℝ :=
  (∑ W ∈ I, exp (sigma W * ξ)) / m.factorial

def A (d : ℕ) (ξ : ℝ) : ℝ := amplitude (largest (2*d+4) d) ξ
def B (d : ℕ) (ξ : ℝ) : ℝ := amplitude (middle (2*d+3) d) ξ
def C (d s : ℕ) (ξ : ℝ) : ℝ := amplitude (markedAt s d s) ξ

/-- Every active label set in the indicated range occurs. -/
theorem supports :
    ∀ d m : ℕ, 0 < d → ∀ I : Finset (Fin m),
      (∃ W ∈ marked m d, active W = I) ↔ d+2 ≤ I.card ∧ I.card ≤ 2*d+2 := by
  sorry

/-- Exact placement identity with any weight on the active size. -/
theorem weighted_powers :
    ∀ (m d n : ℕ) (ρ δ : ℝ) (w : ℕ → ℝ),
      (∑ W ∈ marked m d, w (active W).card * mass ρ δ W ^ n) =
        ∑ s ∈ Icc (d+2) (2*d+2), w s * ((m.choose s : ℝ) *
          ∑ W ∈ markedAt s d s, mass ρ δ W ^ n) := by
  sorry

/-- At every limiting bias the first coefficient is present exactly
when d ≥ 2. All marked degrees in the support interval occur. -/
theorem amplitudes :
    ∀ (d : ℕ) (ξ : ℝ), 0 < d →
      (0 < A d ξ ↔ 2 ≤ d) ∧ 0 < B d ξ ∧
      ∀ s : ℕ, 0 < C d s ξ ↔ d+2 ≤ s ∧ s ≤ 2*d+2 := by
  sorry

/-- The leading sum controls the actual rank remainder for both events. -/
theorem rank_equivalent :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ), 0 < d → 2 ≤ d+j → logarithmic ρ δ →
      R tail d j ρ δ ~[atTop] (L d j ρ δ + U d j ρ δ + V d j ρ δ) := by
  sorry

/-- The first transition is absent at defect one. In the last family
the comparison holds for any two different support sizes. -/
theorem locations :
    ∀ (d j : ℕ) (ρ δ : ℕ → ℝ), 0 < d → logarithmic ρ δ →
      (d = 1 → L d j ρ δ = 0) ∧
      (2 ≤ d → transition (L d j ρ δ) (U d j ρ δ) (offset (2/5) ρ)) ∧
      transition (U d j ρ δ) (V d j ρ δ) (offset (2/3) ρ) ∧
      ∀ s t : ℕ, d+2 ≤ s → s < t → t ≤ 2*d+2 →
        transition (piece d j t ρ δ) (piece d j s ρ δ) (offset 1 ρ) := by
  sorry

/-- When the expected number of zeros moves away from the three
centers, these four equivalents give the successive leading terms. -/
theorem outside :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ), 0 < d → 2 ≤ d+j → logarithmic ρ δ →
      let Q := R tail d j ρ δ
      (2 ≤ d → Tendsto (offset (2/5) ρ) atTop atBot → Q ~[atTop] L d j ρ δ) ∧
      ((d = 1 ∨ Tendsto (offset (2/5) ρ) atTop atTop) →
        Tendsto (offset (2/3) ρ) atTop atBot → Q ~[atTop] U d j ρ δ) ∧
      (Tendsto (offset (2/3) ρ) atTop atTop → Tendsto (offset 1 ρ) atTop atBot →
        Q ~[atTop] piece d j (2*d+2) ρ δ) ∧
      (Tendsto (offset 1 ρ) atTop atTop → Q ~[atTop] piece d j (d+2) ρ δ) := by
  sorry

/-- Bounded offsets retain both neighbors at the first two centers.
At the last center all marked degrees have the same order as V. -/
theorem inside :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ), 0 < d → 2 ≤ d+j → logarithmic ρ δ →
      let Q := R tail d j ρ δ
      (2 ≤ d → offset (2/5) ρ =O[atTop] (fun _ => (1:ℝ)) →
        Q ~[atTop] (L d j ρ δ + U d j ρ δ)) ∧
      (offset (2/3) ρ =O[atTop] (fun _ => (1:ℝ)) →
        Q ~[atTop] (U d j ρ δ + piece d j (2*d+2) ρ δ) ∧
        U d j ρ δ =Θ[atTop] piece d j (2*d+2) ρ δ) ∧
      (offset 1 ρ =O[atTop] (fun _ => (1:ℝ)) →
        Q ~[atTop] V d j ρ δ ∧ ∀ s ∈ Icc (d+2) (2*d+2),
          piece d j s ρ δ =Θ[atTop] V d j ρ δ) := by
  sorry

/-- Exact ratios when the scaled bias converges. The ratio of two
marked contributions includes their coefficients as well as the
difference in degrees. -/
theorem ratios :
    ∀ (d j : ℕ) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      (Tendsto (offset (2/5) ρ) atTop (𝓝 y) →
        Tendsto (fun n => L d j ρ δ n / U d j ρ δ n) atTop (𝓝 (A d ξ / B d ξ * exp (-5*y/2)))) ∧
      (Tendsto (offset (2/3) ρ) atTop (𝓝 y) →
        Tendsto (fun n => U d j ρ δ n / V d j ρ δ n) atTop (𝓝 (B d ξ / C d (2*d+2) ξ * exp (-3*y/2)))) ∧
      (Tendsto (offset 1 ρ) atTop (𝓝 y) → ∀ s t : ℕ, d+2 ≤ s → s < t → t ≤ 2*d+2 →
        Tendsto (fun n => piece d j t ρ δ n / piece d j s ρ δ n) atTop
          (𝓝 (C d t ξ / C d s ξ * exp (((s:ℝ)-t)*y)))) := by
  sorry

/-- At defect two and displacement zero the neighboring degrees have
comparable weights, with ratios 3/2 and 1/3. -/
theorem center_two :
    ∀ (j : ℕ) (ρ δ : ℕ → ℝ),
      Tendsto (offset 1 ρ) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 0) →
      Tendsto (fun n => piece 2 j 5 ρ δ n / piece 2 j 4 ρ δ n) atTop (𝓝 (3/2)) ∧
      Tendsto (fun n => piece 2 j 6 ρ δ n / piece 2 j 5 ρ δ n) atTop (𝓝 (1/3)) := by
  sorry

/-- Any fixed weight on the support size may be inserted before
taking the limit at log n. -/
theorem weighted_limit :
    ∀ (d j : ℕ) (ρ δ w : ℕ → ℝ) (ξ y : ℝ),
      Tendsto (offset 1 ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => (∑ s ∈ Icc (d+2) (2*d+2), w s * piece d j s ρ δ n) /
        (cutoff d ^ n * (n:ℝ)^2)) atTop
        (𝓝 (∑ s ∈ Icc (d+2) (2*d+2), w s * (C d s ξ * exp ((2-(s:ℝ))*y)))) := by
  sorry

/-- The rank profile at two fifths of log n. -/
theorem first_profile :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d → 2 ≤ d+j →
      Tendsto (offset (2/5) ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => R tail d j ρ δ n / (cutoff d ^ n * (n:ℝ)^((6*(d:ℝ)+12)/5)))
        atTop (𝓝 (A d ξ * exp (-(2*(d:ℝ)+4)*y) + B d ξ * exp ((-2*(d:ℝ)-3/2)*y))) := by
  sorry

/-- The rank profile at two thirds of log n. -/
theorem second_profile :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d → 2 ≤ d+j →
      Tendsto (offset (2/3) ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => R tail d j ρ δ n / (cutoff d ^ n * (n:ℝ)^((2*(d:ℝ)+6)/3)))
        atTop (𝓝 (B d ξ * exp ((-2*(d:ℝ)-3/2)*y) + C d (2*d+2) ξ * exp ((-2*(d:ℝ))*y))) := by
  sorry

/-- The last rank profile contains the full polynomial of tilted
coefficients. -/
theorem last_profile :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d → 2 ≤ d+j →
      Tendsto (offset 1 ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => R tail d j ρ δ n / (cutoff d ^ n * (n:ℝ)^2))
        atTop (𝓝 (exp (2*y) * ∑ s ∈ Icc (d+2) (2*d+2), C d s ξ * exp (-y)^s)) := by
  sorry

end FiniteMath.Boundary.Verification.Profile
end
