module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Review.ExpansionSuppProof.Optimal
public import Review.ExpansionSuppProof.BoundaryRate
public import Review.ExpansionSuppProof.Threshold

@[expose] public section

/-! # The rank expansion, the sign of its remainder and the optimal sampling rule

A matrix has `m = n - j` rows and n columns with independent entries. An entry is 0 with
probability ρ, and 1 or -1 with probabilities `(1-ρ)(1/2 ± δ)`. A plane H of relations is a
subspace of `ℝ^m`. The list contains the planes of dimension d whose mass under fair signs
is above half the largest possible mass `2^(-d)`. For a square matrix the relations between
the columns are counted too. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppSampling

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

/-- Matrices with at least one witness in the list L. -/
def union (L : Set (Witness m n)) : Set (Draw m n) := {x | ∃ w ∈ L, Holds w x}

/-- The number of witnesses of a matrix in the list L. -/
def number (L : Set (Witness m n)) (x : Draw m n) : ℕ := {w ∈ L | Holds w x}.ncard

/-- Rank exactly `m - d` if `point` is true, and rank at most `m - d` otherwise. -/
def target (point : Bool) (d m n : ℕ) : Set (Draw m n) :=
  {x | if point then (real x).rank + d = m else (real x).rank + d ≤ m}

/-- The finite sum in Theorem A, for matrices with `n - j` rows and n columns. -/
def terms (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  (if j = 0 then 2 else 1) * ∑ᶠ H ∈ listed (n-j) d, mass ρ δ H ^ n

def remainder (point : Bool) (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ (target point d (n-j) n) - terms d j n ρ δ

/-- The event of the target rank without any listed witness. -/
def missed (point : Bool) (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ (target point d (n-j) n ∩ (union (full d (n-j) n))ᶜ)

/-- The next rank tail plus the expected number of pairs of witnesses. -/
def overlap (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ (target false (d+1) (n-j) n) +
    ∑ x : Draw (n-j) n, law ρ δ x * ((number (full d (n-j) n) x).choose 2 : ℝ)

/-- The zero mass tends to zero and `n δ²` stays bounded. -/
structure Regime (ρ δ : ℕ → ℝ) : Prop where
  prob : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 ∧ |δ n| ≤ 1/2
  zero : Tendsto ρ atTop (𝓝 0)
  bias : ∃ T, ∀ n : ℕ, (n:ℝ) * δ n ^ 2 ≤ T

/-- A probability law on a finite set of matrices. -/
def IsLaw (Q : Draw m n → ℝ) : Prop := (∀ x, 0 ≤ Q x) ∧ ∑ x, Q x = 1

/-- Total variation distance. -/
def tv (P Q : Draw m n → ℝ) : ℝ := (∑ x, |P x - Q x|) / 2

/-- The conditional law given E. -/
def given (ρ δ : ℝ) (E : Set (Draw m n)) (x : Draw m n) : ℝ :=
  if x ∈ E then law ρ δ x / pr ρ δ E else 0

/-- The probability of a witness: the mass of one column or row to the power of
their number. -/
def weight (ρ δ : ℝ) (w : Witness m n) : ℝ :=
  match w with
  | .inl H => mass ρ δ H ^ n
  | .inr H => mass ρ δ H ^ m

/-- Choose a witness from L with probability proportional to its weight, then draw
the matrix conditioned on that witness. -/
def mixture (ρ δ : ℝ) (L : Set (Witness m n)) (x : Draw m n) : ℝ :=
  ∑ᶠ w ∈ L, weight ρ δ w / (∑ᶠ v ∈ L, weight ρ δ v) * given ρ δ {x | Holds w x} x

/-- The distances from the conditional law given F to all laws supported on U. -/
def distances (ρ δ : ℝ) (F U : Set (Draw m n)) : Set ℝ :=
  {r | ∃ Q : Draw m n → ℝ, IsLaw Q ∧ (∀ x ∉ U, Q x = 0) ∧ r = tv (given ρ δ F) Q}

/-- All relations between the rows. -/
def leftKernel (x : Draw m n) : Plane m where
  carrier := {u | ∀ j, ∑ i, u i * real x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    rw [hu j, hv j, add_zero]
  smul_mem' := by
    intro c u hu j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← mul_sum, hu j, mul_zero]

/-- All relations between the columns. -/
def rightKernel (x : Draw m n) : Plane n := leftKernel x.transpose

/-- Rank exactly `m - d`, with a full relation space of normalized mass 1/2 on a counted side. -/
def boundary (d m n : ℕ) : Set (Draw m n) :=
  {x | (real x).rank + d = m ∧
    (beta (leftKernel x) = 1/2 ∨ m = n ∧ beta (rightKernel x) = 1/2)}

/-- The leading term `2c/(3p!) n^S b^n`, with `S = 5` for `d = 1` and `S = 2d+4` otherwise,
`p = max(d-2, 0)`, `b = 2^(-d-1)`, and `c = 2` for squares and 1 otherwise. -/
def leading (d j n : ℕ) : ℝ :=
  2 * (if j = 0 then 2 else 1) / (3 * ((d-2).factorial : ℝ)) *
    (n:ℝ) ^ (if d = 1 then 5 else 2*d+4) * ((1/2:ℝ)^(d+1)) ^ n

/-- The normalized fair mass of a witness. -/
def norm (w : Witness m n) : ℝ :=
  match w with
  | .inl H => beta H
  | .inr H => beta H

/-- The witnesses above the threshold θ. -/
def kept (d m n : ℕ) (θ : ℝ) : Set (Witness m n) := {w ∈ full d m n | θ < norm w}

/-- The values of β in the table of cores with at most d equations. -/
def values (d : ℕ) : Set ℝ :=
  {b | b = 1 ∨ (1 ≤ d ∧ (b = 3/4 ∨ b = 5/8 ∨ b = 35/64)) ∨ (2 ≤ d ∧ b = 9/16) ∨
    ∃ l, 3 ≤ l ∧ l ≤ d+1 ∧ b = 1/2 + 1/2^l}

/-- The planes above a threshold. -/
def above (m d : ℕ) (θ : ℝ) : Set (Plane m) := {H | finrank ℝ H = d ∧ θ < beta H}

variable {d j : ℕ} {ρ δ : ℕ → ℝ}

/-- The sum in Theorem A runs over a finite set of planes. -/
theorem finite (m d : ℕ) : (listed m d).Finite := by
  exact FiniteMath.Boundary.Expansion.Supp.S.finite_list m d

#print axioms finite

/-- The sum in Theorem A is the expected number of witnesses. -/
theorem mean {n : ℕ} (hn : 1 ≤ n) (r t : ℝ) :
    ∑ x : Draw (n-j) n, law r t x * (number (full d (n-j) n) x : ℝ) = terms d j n r t := by
  exact FiniteMath.Boundary.Expansion.Supp.S.mean_eq hn

#print axioms mean

/-- Theorem A, the probability: the remainder has exponential base at most `2^(-d-1)`,
both for rank at most `m - d` and for rank exactly `m - d`. -/
theorem expansion (hd : 1 ≤ d) (hj : 2 ≤ d+j) (R : Regime ρ δ) (point : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |remainder point d j n (ρ n) (δ n)| ^ (1/(n:ℝ)) ≤ (1/2)^(d+1) + ε := by
  exact FiniteMath.Boundary.Expansion.Supp.S.expansion hd hj ⟨R.prob, R.zero, R.bias⟩ point hε

#print axioms expansion

/-- Theorem D. Overlaps are negligible compared with the missed matrices, the remainder is
eventually positive and asymptotic to their probability, and both have base `2^(-d-1)`. -/
theorem sign (hd : 1 ≤ d) (hj : 2 ≤ d+j) (R : Regime ρ δ) (point : Bool) :
    (∀ᶠ n in atTop, 0 < missed point d j n (ρ n) (δ n)) ∧
    Tendsto (fun n => overlap d j n (ρ n) (δ n) / missed point d j n (ρ n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => missed point d j n (ρ n) (δ n) ^ (1/(n:ℝ))) atTop (𝓝 ((1/2)^(d+1))) ∧
    Tendsto (fun n => remainder point d j n (ρ n) (δ n) / missed point d j n (ρ n) (δ n))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => remainder point d j n (ρ n) (δ n) ^ (1/(n:ℝ)))
      atTop (𝓝 ((1/2)^(d+1))) := by
  exact FiniteMath.Boundary.Expansion.Supp.S.sign hd hj ⟨R.prob, R.zero, R.bias⟩ point

#print axioms sign

/-- Theorem E, the sampling rule. From some n on and for all nonempty sublists L at once,
the mixture is a law on the union, and its distance from the target is the least possible. -/
theorem optimal (hd : 1 ≤ d) (hj : 2 ≤ d+j) (R : Regime ρ δ) (point : Bool) :
    ∀ᶠ n : ℕ in atTop, 0 < pr (ρ n) (δ n) (target point d (n-j) n) ∧
      ∀ L : Set (Witness (n-j) n), L ⊆ full d (n-j) n → L.Nonempty →
        let F := target point d (n-j) n
        let r := pr (ρ n) (δ n) (F ∩ (union L)ᶜ) / pr (ρ n) (δ n) F
        IsLaw (mixture (ρ n) (δ n) L) ∧ (∀ x ∉ union L, mixture (ρ n) (δ n) L x = 0) ∧
        tv (given (ρ n) (δ n) F) (mixture (ρ n) (δ n) L) = r ∧
        IsLeast (distances (ρ n) (δ n) F (union L)) r := by
  exact FiniteMath.Boundary.Expansion.Supp.S.optimal hd hj ⟨R.prob, R.zero, R.bias⟩ point

#print axioms optimal

/-- The set `values d` consists of the normalized masses that occur at deficiency d. -/
theorem occurring (d : ℕ) : {b | ∃ (m : ℕ) (H : Plane m), H ∈ listed m d ∧ beta H = b} =
    values d := by
  exact FiniteMath.Boundary.Expansion.Supp.S.occurring d

#print axioms occurring

/-- Theorem E, the rate for a threshold list. With `γ` the largest of 1/2 and the values of β
at most θ, the probability of missing the list has base `2^(-d) γ`, and the least distance
from the target to a law on the union has nth root tending to `γ`. -/
theorem threshold (hd : 1 ≤ d) (hj : 2 ≤ d+j) (R : Regime ρ δ) (point : Bool) {θ : ℝ}
    (hθ : 1/2 ≤ θ ∧ θ < 1) :
    ∃ γ, IsGreatest ({1/2} ∪ {b ∈ values d | b ≤ θ}) γ ∧
      Tendsto (fun n : ℕ => pr (ρ n) (δ n)
        (target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ) ^ (1/(n:ℝ)))
        atTop (𝓝 ((1/2)^d * γ)) ∧
      Tendsto (fun n : ℕ => sInf (distances (ρ n) (δ n) (target point d (n-j) n)
        (union (kept d (n-j) n θ))) ^ (1/(n:ℝ))) atTop (𝓝 γ) := by
  exact FiniteMath.Boundary.Expansion.Supp.S.threshold hd hj ⟨R.prob, R.zero, R.bias⟩ point hθ.2

#print axioms threshold

/-- The reduction theorem of the second part. The sum over the planes above any threshold
θ from 1/2 on leaves a remainder of exponential base at most `2^(-d) θ`. -/
theorem reduction (hd : 1 ≤ d) (hj : 2 ≤ d+j) (R : Regime ρ δ) (point : Bool) {θ : ℝ}
    (hθ : 1/2 ≤ θ ∧ θ < 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      |pr (ρ n) (δ n) (target point d (n-j) n) - (if j = 0 then 2 else 1) *
        ∑ᶠ H ∈ above (n-j) d θ, mass (ρ n) (δ n) H ^ n| ^ (1/(n:ℝ)) ≤ (1/2)^d * θ + ε := by
  exact FiniteMath.Boundary.Expansion.Supp.S.reduction hd hj ⟨R.prob, R.zero, R.bias⟩ point hθ.1 hε

#print axioms reduction

/-- The probability assertions after Theorem F, for fair signs. The remainder is asymptotic
to the same leading term, which implies the lower bound stated there. -/
theorem maximal (hd : 1 ≤ d) (hj : 2 ≤ d+j) :
    Tendsto (fun n => pr 0 0 (boundary d (n-j) n) / leading d j n) atTop (𝓝 1) ∧
    Tendsto (fun n => pr 0 0 (boundary d (n-j) n ∩ (union (full d (n-j) n))ᶜ) / leading d j n)
      atTop (𝓝 1) ∧
    ∀ point, Tendsto (fun n => remainder point d j n 0 0 / leading d j n) atTop (𝓝 1) := by
  exact ⟨(FiniteMath.Boundary.Expansion.Supp.S.boundary_probability hd hj).1, (FiniteMath.Boundary.Expansion.Supp.S.boundary_probability hd hj).2,
    FiniteMath.Boundary.Expansion.Supp.S.fair_remainder hd hj⟩

#print axioms maximal

end FiniteMath.Verification.ExpansionSuppSampling
