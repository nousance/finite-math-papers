module

public import Review.ExpansionSuppProof.Overlap
public import Review.ExpansionSuppProof.Perp
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! # The statement definitions for the rank expansion and their library forms -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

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

/-! ## Translation to the library -/

/-- The library indexes samples by columns. -/
def flip (x : Draw m n) : Sample m n := fun j i => x i j

def flipEquiv (m n : ℕ) : Draw m n ≃ Sample m n := ⟨flip, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩

theorem letter_cast (a : Fin 3) : ((FiniteMath.Boundary.letter a : ℤ) : ℝ) = letter a := by
  fin_cases a <;> simp [FiniteMath.Boundary.letter, letter]

theorem word_apply (y : Word m) : wordVec y = fun i => letter (y i) :=
  funext fun i => letter_cast (y i)

theorem real_flip (x : Draw m n) : realMat (flip x) = real x := by
  ext i j
  exact letter_cast (x i j)

theorem law_flip (ρ δ : ℝ) (x : Draw m n) :
    FiniteMath.Boundary.weight ρ (pos ρ δ) (neg ρ δ) (flip x) = law ρ δ x := by
  exact Finset.prod_comm (s := univ) (t := univ)
    (f := fun (j : Fin n) (i : Fin m) => entry ρ δ (x i j))

theorem pr_eq (ρ δ : ℝ) (E : Set (Draw m n)) (P : Sample m n → Prop) (h : ∀ x, x ∈ E ↔ P (flip x)) :
    pr ρ δ E = prob ρ (pos ρ δ) (neg ρ δ) P := by
  unfold pr prob
  refine Fintype.sum_equiv (flipEquiv m n) _ _ fun x => ?_
  rw [show flipEquiv m n x = flip x from rfl, law_flip]
  exact if_congr (h x) rfl rfl

theorem mass_eq (ρ δ : ℝ) (H : Plane m) : mass ρ δ H = actual ρ (pos ρ δ) (neg ρ δ) (perp H) := by
  unfold mass actual
  refine sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  rw [mem_perp, word_apply]
  rfl

theorem fair_eq (H : Plane m) : mass 0 0 H = fair (perp H) := by
  rw [mass_eq, show pos 0 0 = 1/2 by norm_num [pos], show neg 0 0 = 1/2 by norm_num [neg]]
  exact Core.column_fair _

theorem mem_listed {d : ℕ} {H : Plane m} : H ∈ listed m d ↔ perp H ∈ Correction.strict m d := by
  rw [perp_mem_strict]
  unfold listed beta Supp.beta
  rw [Set.mem_ofPred_eq, fair_eq]

end FiniteMath.Boundary.Expansion.Supp.S
end
