module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # The definitions of the statement file `ExpansionSuppBounds` -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppBounds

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

/-- The number B, the probability of the target rank without any listed witness. -/
def missed (point : Bool) (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ (target point d (n-j) n ∩ (union (full d (n-j) n))ᶜ)

/-- The number Z, the next rank tail plus the expected number of pairs of witnesses. -/
def overlap (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ (target false (d+1) (n-j) n) +
    ∑ x : Draw (n-j) n, law ρ δ x * ((number (full d (n-j) n) x).choose 2 : ℝ)

/-- The zero mass tends to zero and `n δ²` stays bounded. -/
structure Regime (ρ δ : ℕ → ℝ) : Prop where
  prob : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 ∧ |δ n| ≤ 1/2
  zero : Tendsto ρ atTop (𝓝 0)
  bias : ∃ T, ∀ n : ℕ, (n:ℝ) * δ n ^ 2 ≤ T

/-- The labels which occur in some relation. -/
def active (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The number `b_i`, the probability of success when position i is zero and the other
positions are fair signs. -/
def one (H : Plane m) (i : Fin m) : ℝ :=
  (univ.filter fun y : Fin m → Bool =>
    Satisfies H (Function.update (fun k => sign (y k)) i 0)).card / 2 ^ m

/-- The gain `g = Σ b_i / b` over the active labels. -/
def gain (H : Plane m) : ℝ := ∑ i ∈ active H, one H i / mass 0 0 H

/-- The space spanned by the sign vectors which satisfy H. -/
def signSpan (H : Plane m) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ {y | (∀ i, y i = 1 ∨ y i = -1) ∧ Satisfies H y}

/-- Witness I: `x_1+x_2+x_3+x_4+2x_5 = 0` and `d-1` disjoint equality pairs. -/
def fiveRows (d : ℕ) (i : Fin d) (k : Fin (2*d+3)) : ℝ :=
  if i.val = 0 then if k.val < 4 then 1 else if k.val = 4 then 2 else 0
  else if k.val = 2 * i.val + 3 then 1 else if k.val = 2 * i.val + 4 then -1 else 0

def five (d : ℕ) : Plane (2*d+3) := Submodule.span ℝ (Set.range (fiveRows d))

/-- Witness II: `(x_1+x_2)/2 = y` and `d-1` further coordinates equal to `x_1`. The order of
the coordinates is `x_1, x_2, y`, copies. -/
def averageRows (d : ℕ) (i : Fin d) (k : Fin (d+2)) : ℝ :=
  if i.val = 0 then if k.val < 2 then 1/2 else if k.val = 2 then -1 else 0
  else if k.val = 0 then 1 else if k.val = i.val + 2 then -1 else 0

def average (d : ℕ) : Plane (d+2) := Submodule.span ℝ (Set.range (averageRows d))

/-- The relations of H, placed on the rows `e 0, e 1, ...`. -/
def place {s : ℕ} (e : Fin s ↪ Fin m) (H : Plane s) : Plane m where
  carrier := {u | (∀ k ∉ Set.range e, u k = 0) ∧ u ∘ e ∈ H}
  zero_mem' := ⟨fun _ _ => rfl, H.zero_mem⟩
  add_mem' := fun hu hv => ⟨fun k hk => by simp [hu.1 k hk, hv.1 k hk], H.add_mem hu.2 hv.2⟩
  smul_mem' := fun c _ hu => ⟨fun k hk => by simp [hu.1 k hk], H.smul_mem c hu.2⟩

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

/-- The sum in the bound for Z. -/
def copySum (d n : ℕ) (l : ℝ) : ℝ := ∑ s ∈ Icc (d+2) (2*d+2), (n:ℝ) ^ s * Real.exp (-(s * l))

/-- The lower bound for B from a witness with s labels and gain g. -/
def bound (d n s : ℕ) (g c C ρ : ℝ) : ℝ :=
  c * ((1/2)^(d+1)) ^ n * (n:ℝ) ^ s * Real.exp (-((s - g) * (n * ρ)) - C * (1 + n * ρ^2))

/-- The first witness for `n ρ ≤ log n`, and the second one for larger ρ. -/
def switched (d n : ℕ) (c C ρ : ℝ) : ℝ :=
  if n * ρ ≤ Real.log n then bound d n (2*d+3) (3/2) c C ρ else bound d n (d+2) 2 c C ρ

variable {d j : ℕ}

end FiniteMath.Verification.ExpansionSuppBounds
