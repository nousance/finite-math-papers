module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Review.ExpansionSuppProof.SecondScale

@[expose] public section

/-! # Signed copies and the limits in the joint window

A matrix has `m = n - j` rows and n columns with independent entries. An entry is 0 with
probability ρ, and 1 or -1 with probabilities `(1-ρ)(1/2 ± δ)`. In the joint window
`nρ - log n` tends to y and `nδ²` tends to t. Write `q = exp(-y)`. A plane H of relations
is a subspace of `ℝ^m`. The list contains the planes of dimension d whose mass under fair
signs is above half the largest possible mass `2^(-d)`. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppCopies

open Module Finset Filter Topology
open scoped Classical

/-- A plane of relations between m rows. -/
abbrev Plane (m : ℕ) := Submodule ℝ (Fin m → ℝ)

/-- An array with entries 0, 1, 2, which stand for the values 0, 1, -1. -/
abbrev Draw (m n : ℕ) := Matrix (Fin m) (Fin n) (Fin 3)

variable {m n : ℕ}

def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The law of one entry: zero with probability ρ, and signs with bias δ. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def real (x : Draw m n) : Matrix (Fin m) (Fin n) ℝ := x.map letter

/-- The law of a matrix with independent entries. -/
def law (ρ δ : ℝ) (x : Draw m n) : ℝ := ∏ i, ∏ j, entry ρ δ (x i j)

def pr (ρ δ : ℝ) (E : Set (Draw m n)) : ℝ := ∑ x, if x ∈ E then law ρ δ x else 0

def Satisfies (H : Plane m) (y : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * y i = 0

/-- The probability that one random column satisfies every relation in H. -/
def mass (ρ δ : ℝ) (H : Plane m) : ℝ :=
  ∑ y : Fin m → Fin 3, if Satisfies H fun i => letter (y i) then ∏ i, entry ρ δ (y i) else 0

/-- The mass under fair signs, normalized by the largest mass in this dimension. -/
def beta (H : Plane m) : ℝ := 2 ^ finrank ℝ H * mass 0 0 H

/-- The planes above half the leading mass. -/
def listed (m d : ℕ) : Set (Plane m) := {H | finrank ℝ H = d ∧ 1/2 < beta H}

/-- A witness is a plane of relations between rows, or one between columns. -/
abbrev Witness (m n : ℕ) := Plane m ⊕ Plane n

/-- The full list. Relations between columns are counted for squares only. -/
def full (d m n : ℕ) : Set (Witness m n) :=
  {w | match w with
    | .inl H => H ∈ listed m d
    | .inr H => m = n ∧ H ∈ listed n d}

def Holds (w : Witness m n) (x : Draw m n) : Prop :=
  match w with
  | .inl H => ∀ j, Satisfies H fun i => real x i j
  | .inr H => ∀ i, Satisfies H fun j => real x i j

/-- The number of witnesses of a matrix in the list L. -/
def number (L : Set (Witness m n)) (x : Draw m n) : ℕ := {w ∈ L | Holds w x}.ncard

/-- Rank exactly `m - d` if `point` is true, and rank at most `m - d` otherwise. -/
def target (point : Bool) (d m n : ℕ) : Set (Draw m n) :=
  {x | if point then (real x).rank + d = m else (real x).rank + d ≤ m}

/-- The planes above a threshold. -/
def above (m d : ℕ) (θ : ℝ) : Set (Plane m) := {H | finrank ℝ H = d ∧ θ < beta H}

/-- The coordinates used by some relation in H. -/
def active (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The sign words which satisfy every relation in H. -/
def solutions (H : Plane m) : Finset (Fin m → Bool) :=
  univ.filter fun y => Satisfies H fun i => sign (y i)

/-- The coefficient in Lemma C1. It is twice the mean of `(∑ yᵢ)² - s` for fair signs
conditioned on the relations, where the sum runs over the s active coordinates. -/
def tilt (H : Plane m) : ℝ :=
  2 * ((∑ y ∈ solutions H, ((∑ i ∈ active H, sign (y i))^2 - (active H).card)) /
    (solutions H).card)

/-- The planes on s labels which use every label and have normalized mass β. -/
def level (s d : ℕ) (β : ℝ) : Set (Plane s) :=
  {H | finrank ℝ H = d ∧ active H = univ ∧ beta H = β}

/-- The joint window. -/
structure Joint (ρ δ : ℕ → ℝ) (y t : ℝ) : Prop where
  prob : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 ∧ |δ n| ≤ 1/2
  zeros : Tendsto (fun n : ℕ => (n:ℝ) * ρ n - Real.log n) atTop (𝓝 y)
  bias : Tendsto (fun n : ℕ => (n:ℝ) * δ n ^ 2) atTop (𝓝 t)

/-- The orientation sum of one copy block of size l. -/
def block (l : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 l, ((l-1).choose (i-1) : ℝ) * Real.exp (2 * ((2*(i:ℝ) - l)^2 - l) * t)

/-- The copy profiles. The entry `a i` is the number of blocks of size `i+2`, for i below d.
Larger blocks cannot occur, and each entry is at most d. -/
def profiles (d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => range (d+1)).filter fun a => ∑ i, (i.val+1) * a i = d

/-- The expected distance between the indicator of the rank event and the number of witnesses. -/
def deviation (d j n : ℕ) (ρ δ : ℝ) : ℝ := ∑ x : Draw (n-j) n, law ρ δ x *
  |(if x ∈ target false d (n-j) n then (1:ℝ) else 0) - number (full d (n-j) n) x|

variable {d j : ℕ} {ρ δ : ℕ → ℝ} {y t : ℝ}

/-- Lemma C1. The limit of one listed plane with its own orientation. -/
theorem oriented {H : Plane m} (hH : H ∈ listed m d) (h : Joint ρ δ y t) :
    Tendsto (fun n : ℕ => (n:ℝ)^(active H).card * (mass (ρ n) (δ n) H / mass 0 0 H)^n) atTop
      (𝓝 (Real.exp (-y) ^ (active H).card * Real.exp (tilt H * t))) := by
  exact FiniteMath.Boundary.Expansion.Supp.S.oriented_plane hH ⟨h.prob, h.zeros, h.bias⟩

#print axioms oriented

/-- The sums in the next theorem are finite. -/
theorem finite {β : ℝ} (hβ : 1/2 < β) :
    (∀ s, (level s d β).Finite) ∧ ∀ s, (level s d β).Nonempty → s ≤ 2*d+6 := by
  exact FiniteMath.Boundary.Expansion.Supp.S.level_finite hβ

#print axioms finite

/-- One formula for every retained mass `2^(-d) β`, after subtracting the exact sum over the
planes of larger mass. Both rank events are covered. -/
theorem retained (hd : 1 ≤ d) (hj : 2 ≤ d+j) (h : Joint ρ δ y t) (point : Bool)
    {β : ℝ} (hβ : 1/2 < β) :
    Tendsto (fun n : ℕ => (pr (ρ n) (δ n) (target point d (n-j) n) -
      (if j = 0 then 2 else 1) * ∑ᶠ H ∈ above (n-j) d β, mass (ρ n) (δ n) H ^ n) / (β / 2^d)^n)
      atTop (𝓝 ((if j = 0 then 2 else 1) * ∑ᶠ s : ℕ, Real.exp (-y)^s / s.factorial *
        ∑ᶠ H ∈ level s d β, Real.exp (tilt H * t))) := by
  exact FiniteMath.Boundary.Expansion.Supp.S.retained_plane hd hj ⟨h.prob, h.zeros, h.bias⟩ point hβ

#print axioms retained

/-- Theorem C. The limit is a sum over the copy profiles. -/
theorem copies (hd : 1 ≤ d) (hj : 2 ≤ d+j) (h : Joint ρ δ y t) (point : Bool) :
    Tendsto (fun n : ℕ => (2:ℝ)^(d*n) * pr (ρ n) (δ n) (target point d (n-j) n)) atTop
      (𝓝 ((if j = 0 then 2 else 1) *
        ∑ a ∈ profiles d, Real.exp (-y)^(∑ i : Fin d, (i.val+2) * a i) *
          ∏ i : Fin d, (block (i.val+2) t ^ a i /
            ((i.val+2).factorial ^ a i * (a i).factorial)))) := by
  exact FiniteMath.Boundary.Expansion.Supp.S.copies_limit hd hj ⟨h.prob, h.zeros, h.bias⟩ point

#print axioms copies

/-- The display for square matrices of defect two. -/
theorem square (h : Joint ρ δ y t) (point : Bool) :
    let q := Real.exp (-y)
    Tendsto (fun n : ℕ => (2:ℝ)^(2*n) * pr (ρ n) (δ n) (target point 2 n n)) atTop
      (𝓝 (q^4 * Real.cosh (4*t)^2 + q^3/3 * (Real.exp (12*t) + 3 * Real.exp (-4*t)))) := by
  have h1 := FiniteMath.Boundary.Expansion.Supp.S.copies_limit (d := 2) (j := 0) (by norm_num) (by norm_num)
    ⟨h.prob, h.zeros, h.bias⟩ point
  rw [ite_eq_left rfl, FiniteMath.Boundary.Expansion.Supp.S.square_two] at h1
  exact h1

#print axioms square

/-- The second scale for square matrices of defect two. After subtracting the exact sum over
the planes of mass 1/4, the next term has order `(3/16)^n`. Here `q = exp(-y)`. -/
theorem second (h : Joint ρ δ y t) (point : Bool) :
    let q := Real.exp (-y)
    let F := fun n : ℕ =>
      2 * ∑ᶠ H ∈ {H : Plane n | finrank ℝ H = 2 ∧ beta H = 1}, mass (ρ n) (δ n) H ^ n
    Tendsto (fun n : ℕ => (pr (ρ n) (δ n) (target point 2 n n) - F n) / (3/16)^n) atTop
      (𝓝 (q^6/24 * ((Real.exp (4*t) + Real.exp (-4*t)) *
          (Real.exp (-8*t) + 4 + 3 * Real.exp (8*t/3))) +
        q^5/6 * (3 * Real.exp (-8*t) + 6 * Real.exp (-(8*t/3)) + 3 * Real.exp (8*t/3) +
          4 * Real.exp (8*t)))) := by
  exact FiniteMath.Boundary.Expansion.Supp.Second.second ⟨h.prob, h.zeros, h.bias⟩ point

#print axioms second

/-- The counts behind the conditional probabilities. The deviation is the sum of the
probability of no witness and the expected excess, and its base is exactly `2^(-d-1)`. Given
the rank event, the probability that the number of witnesses is not one has base 1/2. -/
theorem conditional (hd : 1 ≤ d) (hj : 2 ≤ d+j) (hp : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 ∧ |δ n| ≤ 1/2)
    (hz : Tendsto ρ atTop (𝓝 0)) (hb : ∃ T, ∀ n : ℕ, (n:ℝ) * δ n ^ 2 ≤ T) :
    (∀ n, deviation d j n (ρ n) (δ n) =
      pr (ρ n) (δ n) {x | x ∈ target false d (n-j) n ∧ number (full d (n-j) n) x = 0} +
      ∑ x : Draw (n-j) n, law (ρ n) (δ n) x * ((number (full d (n-j) n) x - 1 : ℕ) : ℝ)) ∧
    Tendsto (fun n : ℕ => deviation d j n (ρ n) (δ n) ^ (1/(n:ℝ))) atTop (𝓝 ((1/2)^(d+1))) ∧
    Tendsto (fun n : ℕ => (pr (ρ n) (δ n) {x | x ∈ target false d (n-j) n ∧
      number (full d (n-j) n) x ≠ 1} / pr (ρ n) (δ n) (target false d (n-j) n)) ^ (1/(n:ℝ)))
      atTop (𝓝 (1/2)) := by
  refine ⟨fun n => ?_, FiniteMath.Boundary.Expansion.Supp.S.conditional hd hj ⟨hp, hz, hb⟩⟩
  exact FiniteMath.Boundary.Expansion.Supp.S.deviation_number

#print axioms conditional

end FiniteMath.Verification.ExpansionSuppCopies
