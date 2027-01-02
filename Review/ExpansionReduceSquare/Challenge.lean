module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic

@[expose] public section

/-! # The reduction theorem step by step: square exclusion, overlaps and the union

`Review.ExpansionReduceSteps` ends with the residual bound for `m = n - j` rows with `j ≥ 1`. This file
states the steps for square matrices, the count of the union and the theorem that they give. The
definitions of `Review.ExpansionTermsReduction` and `Review.ExpansionReduceSteps` are repeated under their
own names. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology Matrix
open scoped Classical ENNReal

variable {m n d N : ℕ}

/-- The values 0, 1 and -1 of an entry. -/
def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The law of an entry: zero with probability `ρ`, and signs with bias `δ`. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1 - ρ) * (1/2 + δ), (1 - ρ) * (1/2 - δ)]

/-- The parameters of a law. -/
def IsLaw (ρ δ : ℝ) : Prop := 0 ≤ ρ ∧ ρ ≤ 1 ∧ |δ| ≤ 1/2

/-- An array of symbols for the entries of a matrix. -/
abbrev Draw (m n : ℕ) := Matrix (Fin m) (Fin n) (Fin 3)

def real (x : Draw m n) : Matrix (Fin m) (Fin n) ℝ := x.map letter

/-- The probability of an event when the entries are independent. -/
def pr (ρ δ : ℝ) (E : Set (Draw m n)) : ℝ :=
  ∑ x, if x ∈ E then ∏ i, ∏ j, entry ρ δ (x i j) else 0

/-- The laws allowed for `n` columns: `ρ_n` tends to zero and `n δ_n²` stays bounded. -/
structure Regime (ρ δ : ℕ → ℝ) : Prop where
  law : ∀ n, IsLaw (ρ n) (δ n)
  zero : Tendsto ρ atTop (𝓝 0)
  bias : ∃ T, ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T

/-- The upper limit of `|z_n|^(1/n)`. It may be infinite. -/
def base (z : ℕ → ℝ) : ℝ≥0∞ := limsup (fun n => ‖z n‖ₑ ^ (1 / (n : ℝ))) atTop

/-- A space of relations between `m` rows. -/
abbrev Relations (m : ℕ) := Submodule ℝ (Fin m → ℝ)

def Satisfies (H : Relations m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The probability that a random column satisfies all relations. At `ρ = δ = 0` this is the fair
mass `h(H)`. -/
def mass (ρ δ : ℝ) (H : Relations m) : ℝ :=
  ∑ y : Fin m → Fin 3, if Satisfies H fun i => letter (y i) then ∏ i, entry ρ δ (y i) else 0

/-- The spaces of dimension `d` with `h(H) > θ 2^(-d)`. -/
def listed (θ : ℝ) (m d : ℕ) : Set (Relations m) :=
  {H | finrank ℝ H = d ∧ θ * (1/2) ^ d < mass 0 0 H}

/-- The largest atom of an entry. -/
def atom (ρ δ : ℝ) : ℝ := max ρ (max ((1 - ρ) * (1/2 + δ)) ((1 - ρ) * (1/2 - δ)))

/-- The Euclidean norm. -/
def norm₂ {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-- Distance at most `ν` from a vector on at most `α N` coordinates. -/
def Compressible (α ν : ℝ) (x : Fin N → ℝ) : Prop :=
  ∃ y : Fin N → ℝ, ((univ.filter fun i => y i ≠ 0).card : ℝ) ≤ α * N ∧ norm₂ (x - y) ≤ ν

end FiniteMath.Verification.ExpansionTermsReduction

namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Matrix ExpansionTermsReduction
open scoped Classical

variable {m n : ℕ}

/-- Every column of `A` satisfies the relations in `H`: the space `H` is a left witness. -/
def Witness (H : Relations m) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j, Satisfies H fun i => A i j

/-- Some listed space of dimension `d` is a left witness. -/
def HasListed (θ : ℝ) (d : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ H ∈ listed θ m d, Witness H A

/-- The rank of the head `M_S`, the rows of `A` in `S`. -/
def headRank (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (A.submatrix (fun i : S => (i : Fin m)) id).rank

end FiniteMath.Verification.ExpansionReduceSteps

namespace FiniteMath.Verification.ExpansionReduceSquare

open Finset Filter Module Topology Matrix ExpansionTermsReduction ExpansionReduceSteps
open scoped Classical ENNReal

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

/-- A relation between the rows of `A` in `S`. -/
def Relation (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) : Prop :=
  c ᵥ* A = 0 ∧ ∀ i ∉ S, c i = 0

/-- A nonzero relation between at most `8 (d - 1)` rows. -/
def Short (d : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ S : Finset (Fin m), S.card ≤ 8 * (d - 1) ∧ ∃ c, c ≠ 0 ∧ Relation S A c

/-- The rank event for a square matrix, without a listed witness on either side. -/
def Residual (θ : ℝ) (d : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.rank + d ≤ n ∧ ¬ HasListed θ d A ∧ ¬ HasListed θ d Aᵀ

/-! ## A relation on few indices -/

/-- The pivot bound for a span: a random row lies in the span of `k` given vectors with probability at
most `p^(n - k)`. -/
theorem span_cost {ρ δ : ℝ} (h : IsLaw ρ δ) (g : Fin k → Fin n → ℝ) :
    (∑ y : Fin n → Fin 3, if (fun i => letter (y i)) ∈ Submodule.span ℝ (Set.range g) then
      ∏ i, entry ρ δ (y i) else 0) ≤ atom ρ δ ^ (n - k) := by
  sorry

/-- Row `i` is deleted, and it occurs in a short relation. The increasing map `e` lists the other rows.
They have no listed left witness for `d - 1`. -/
theorem short_unlisted (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
      ∃ (i : Fin n) (e : Fin (n - 1) ↪o Fin n) (T : Finset (Fin n)) (c : Fin n → ℝ),
        (∀ r, e r ≠ i) ∧ T.card ≤ 8 * (d - 1) ∧ c i ≠ 0 ∧ Relation T (real x) c ∧
          ¬ HasListed θ (d - 1) ((real x).submatrix e id)}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  sorry

/-- If the other rows have a listed left witness, then a set of at most `16 (d - 1)` rows has `d`
independent relations. -/
theorem short_listed (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {A : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    {e : Fin (n - 1) ↪o Fin n} {T : Finset (Fin n)} {c : Fin n → ℝ} (he : ∀ r, e r ≠ i)
    (hT : T.card ≤ 8 * (d - 1)) (hi : c i ≠ 0) (hc : Relation T A c)
    (hW : HasListed θ (d - 1) (A.submatrix e id)) :
    ∃ S : Finset (Fin n), S.card ≤ 16 * (d - 1) ∧ headRank S A + d ≤ S.card := by
  sorry

/-- The rank event with a short relation between rows and without a listed left witness. By
transposition the bound holds for columns as well. -/
theorem short_case (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ HasListed θ d (real x) ∧
      Short d (real x)}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) ∧
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ HasListed θ d (real x)ᵀ ∧
      Short d (real x)ᵀ}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  sorry

/-! ## No short relation -/

/-- The rank event with an incompressible unit vector in the right kernel, without a short relation
between rows. The base does not depend on `α` and `ν`. -/
theorem right_normal (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) {α ν : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
      ∃ v, norm₂ v = 1 ∧ ¬ Compressible α ν v ∧ real x *ᵥ v = 0}) ≤
        ENNReal.ofReal (θ * (1/2) ^ (d - 1) * (1/2)) := by
  sorry

/-- The rank event without incompressible unit vectors in the kernels. -/
theorem no_normal (h : Regime ρ δ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀, ∀ᶠ n : ℕ in atTop,
      pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧
        (∀ u, norm₂ u = 1 → u ᵥ* real x = 0 → Compressible α ν u) ∧
        ∀ v, norm₂ v = 1 → real x *ᵥ v = 0 → Compressible α ν v} ≤ (((1/2) ^ d) ^ 2 + ε) ^ n := by
  sorry

/-- The rank event without a short relation on either side. -/
theorem long_case (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n ∧ ¬ Short d (real x) ∧
      ¬ Short d (real x)ᵀ}) ≤ ENNReal.ofReal (max (θ * (1/2) ^ (d - 1) * (1/2)) (((1/2) ^ d) ^ 2)) := by
  sorry

/-- Square exclusion. -/
theorem square_residual (h : Regime ρ δ) (hd : 2 ≤ d) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw n n | Residual θ d (real x)}) ≤
      ENNReal.ofReal (θ * (1/2) ^ d) := by
  sorry

/-! ## Counting the union -/

/-- A witness forces the rank event and has probability `h_n(H)^n`. -/
theorem witness_mass (ρ δ : ℝ) (H : Relations m) :
    (∀ A : Matrix (Fin m) (Fin n) ℝ, Witness H A → A.rank + finrank ℝ H ≤ m) ∧
      pr ρ δ {x : Draw m n | Witness H (real x)} = mass ρ δ H ^ n := by
  sorry

/-- Two witnesses on one side. -/
theorem same_side {ρ δ : ℝ} (h : IsLaw ρ δ) {H H' : Relations m} (hH : finrank ℝ H = d)
    (hH' : finrank ℝ H' = d) (hne : H ≠ H') :
    pr ρ δ {x : Draw m n | Witness H (real x) ∧ Witness H' (real x)} ≤ atom ρ δ ^ ((d + 1) * n) := by
  sorry

/-- The number of listed spaces is polynomial in the number of rows. -/
theorem listed_count (d : ℕ) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    ∃ C : ℕ, ∀ m, (listed θ m d).Finite ∧ (listed θ m d).ncard ≤ C * (m + 1) ^ (8 * d) := by
  sorry

/-- Two witnesses on opposite sides, summed over all pairs. -/
theorem opposite_sides (h : Regime ρ δ) (d : ℕ) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => ∑ᶠ H ∈ listed θ n d, ∑ᶠ H' ∈ listed θ n d,
      pr (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ}) ≤
        ENNReal.ofReal (((1/2) ^ d) ^ 2) := by
  sorry

/-- The first two Bonferroni bounds. Each pair of events occurs twice in the double sum. -/
theorem bonferroni {ρ δ : ℝ} (h : IsLaw ρ δ) {ι : Type} (S : Finset ι) (E : ι → Set (Draw m n)) :
    ∑ i ∈ S, pr ρ δ (E i) -
        (1/2) * ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) ≤
      pr ρ δ {x | ∃ i ∈ S, x ∈ E i} ∧
    pr ρ δ {x | ∃ i ∈ S, x ∈ E i} ≤ ∑ i ∈ S, pr ρ δ (E i) := by
  sorry

/-- The tail at the next defect. -/
theorem next_defect {j d : ℕ} (hreg : 1 ≤ j ∧ 1 ≤ d ∨ j = 0 ∧ 2 ≤ d) (h : Regime ρ δ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + (d + 1) ≤ n - j}) ≤
      ENNReal.ofReal ((1/2) ^ (d + 1)) := by
  sorry

/-- The reduction theorem, from the steps above. The constant `a` is 1 for `j ≥ 1` and 2 for square
matrices with `d ≥ 2`. -/
theorem reduction {j d : ℕ} {a θ : ℝ}
    (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2) (hθ : 1/2 ≤ θ) (h : Regime ρ δ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤ ENNReal.ofReal (θ * (1/2) ^ d) ∧
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤
      ENNReal.ofReal (θ * (1/2) ^ d) := by
  sorry

end FiniteMath.Verification.ExpansionReduceSquare
end
