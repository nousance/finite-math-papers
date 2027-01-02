module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Review.BallsTiltProof.DisjointTilt

@[expose] public section

/-! # Tilting by the penalty for many disjoint high scores

Companion to Paper 8, Rank distance in regular binary matrices, the lemma on the weight Q = exp(-D),
where D penalizes large collections of disjoint sets of h columns with high scores. A table has n
rows, n columns and exactly d ones on every line. The rows are divided into groups of K or K + 1
rows, K = ⌈(log n)^(2/3)⌉, except for some rows that are set aside. The rows set aside and the number
of ones in each column of each group are fixed. The law of the remaining rows, uniform under these
conditions, stays admissible after tilting by Q: an event on few groups keeps nearly its probability
when all other groups are fixed. The transposed statement is the same statement for the transposed
tables. -/

noncomputable section
namespace FiniteMath.Verification.BallsDisjointTilt
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

/-! ## Groups of rows -/

section groups
variable {n : ℕ} {G : Type} [Fintype G]

/-- The size of the groups is K or K + 1 with K = ⌈(log n)^(2/3)⌉. -/
def width (n : ℕ) : ℕ := ⌈Real.log n ^ (2 / 3 : ℝ)⌉₊

/-- ρ i is the group of the row i, or none for a row that is set aside. -/
def Grouped (ρ : Fin n → Option G) : Prop := ∀ g, #{i | ρ i = some g} = width n ∨ #{i | ρ i = some g} = width n + 1

/-- The number of ones of column j in the rows of the group g. -/
def total (ρ : Fin n → Option G) (X : Table n) (g : G) (j : Fin n) : ℕ := #{i | ρ i = some g ∧ X i j = true}

/-- X and Y have the same rows set aside and the same group totals. -/
def Same (ρ : Fin n → Option G) (X Y : Table n) : Prop :=
  (∀ i, ρ i = none → X i = Y i) ∧ ∀ g j, total ρ X g j = total ρ Y g j

/-- The environment of X₀: the tables with the same rows set aside and the same group totals. -/
def environment (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) : Finset (Table n) := {X ∈ tables n d | Same ρ X₀ X}

/-- X and Y agree on all rows outside the groups F. -/
def AgreeOff (ρ : Fin n → Option G) (F : Finset G) (X Y : Table n) : Prop := ∀ i, (∀ g ∈ F, ρ i ≠ some g) → X i = Y i

/-- E depends only on the rows of the groups F. -/
def Only (ρ : Fin n → Option G) (F : Finset G) (E : Table n → Prop) : Prop :=
  ∀ X Y : Table n, (∀ i, ∀ g ∈ F, ρ i = some g → X i = Y i) → (E X ↔ E Y)

/-- The uniform probability of E in the environment of X₀. -/
def pr (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (E : Table n → Prop) : ℝ :=
  (#{X ∈ environment ρ d X₀ | E X} : ℝ) / #(environment ρ d X₀)

/-- W is a law on the environment of X₀ with full support, and after fixing the rows of all but at
most k groups any event on the free groups of uniform probability p has probability p up to
alpha p + beta, uniformly in the fixed rows. -/
structure Admissible (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (W : Table n → ℝ) (k : ℕ) (α β : ℝ) : Prop where
  full : ∀ X ∈ environment ρ d X₀, 0 < W X
  one : ∑ X ∈ environment ρ d X₀, W X = 1
  close : ∀ F : Finset G, #F ≤ k → ∀ X₁ ∈ environment ρ d X₀, ∀ E, Only ρ F E →
    |(∑ X ∈ environment ρ d X₀ with AgreeOff ρ F X₁ X ∧ E X, W X) / (∑ X ∈ environment ρ d X₀ with AgreeOff ρ F X₁ X, W X) - pr ρ d X₀ E| ≤
      α * pr ρ d X₀ E + β

end groups

/-! ## Scores of the columns -/

/-- The mean of F(B) for B binomial with parameters h and p. -/
def mean (h : ℕ) (p : ℝ) (F : ℕ → ℝ) : ℝ := ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * F t

/-- The slope beta = Cov(f(B), B) / (h p (1 - p)). -/
def slope (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  mean h p (fun t => (f t - mean h p f) * (t - h * p)) / (h * (p * (1 - p)))

/-- The distance tau of f from the affine functions, see `tau_least` in the folder BallsNormal. -/
def tau (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (mean h p fun t => (f t - mean h p f - slope h p f * (t - h * p)) ^ 2)

/-- The normalized residual g, as a function of the number t of ones. -/
def residual (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (f t - mean h p f - slope h p f * (t - h * p)) / tau h p f

/-- The normalized score W of the set I of columns. -/
def score {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Finset (Fin n)) : ℝ :=
  ∑ i, residual h p f #{j ∈ I | X i j = true}

/-- f is not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

/-! ## The penalty -/

/-- The level u = u₀ + x / u₀ with u₀ = sqrt((2 h - 1) log n). -/
def level (h n : ℕ) (x : ℝ) : ℝ := √((2 * h - 1) * Real.log n) + x / √((2 * h - 1) * Real.log n)

/-- Λ = binom(n, h) times the standard normal tail at the level u. -/
def rate (h n : ℕ) (x : ℝ) : ℝ := n.choose h * (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (level h n x))

/-- R = n^(3/8). -/
def ramp (n : ℕ) : ℝ := (n : ℝ) ^ (3 / 8 : ℝ)

/-- w = (log n)^2. -/
def weight (n : ℕ) : ℝ := Real.log n ^ 2

/-- phi_a(v): the square of (v - a) / R cut to the interval from 0 to 1. -/
def excess (R a v : ℝ) : ℝ := min 1 (max 0 ((v - a) / R)) ^ 2

/-- The collections of disjoint sets of h lines, including the empty collection. -/
def families (n h : ℕ) : Finset (Finset (Finset (Fin n))) :=
  {P | (∀ I ∈ P, #I = h) ∧ ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J}

/-- The penalty D = min(10 Λ, w max over the disjoint collections of the sum of phi_a(W_I)). -/
def penalty {n : ℕ} (h : ℕ) (Λ w R a : ℝ) (W : Finset (Fin n) → ℝ) : ℝ :=
  min (10 * Λ) (w * (families n h).sup' ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩ fun P => ∑ I ∈ P, excess R a (W I))

/-- The weight Q = exp(-D) of a table, with the scores of the sets of h columns. -/
def Q {n : ℕ} (h d : ℕ) (f : ℕ → ℝ) (x a : ℝ) (X : Table n) : ℝ :=
  Real.exp (-penalty h (rate h n x) (weight n) (ramp n) a (score h (d / n) f X))

lemma conv {n l d : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ : Table n} {W : Table n → ℝ} {α β : ℝ} (H : BallsRows.Admissible ρ d X₀ W l α β) :
    Admissible ρ d X₀ W l α β := ⟨H.full, H.one, H.close⟩

/-- For every number l of free groups (l = 2 h in the paper), every eps > 0 and A, all large n, all
degrees d between eta n and (1 - eta) n, all divisions of rows into groups, all environments, all x
in a bounded range and all real a, the uniform law of the environment tilted by the column weight Q
is admissible with errors eps and n^(-A). -/
theorem disjoint_tilt {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) (x₁ : ℝ) (l A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped ρ → ∀ X₀ ∈ tables n d, ∀ x a : ℝ, |x| ≤ x₁ →
        Admissible ρ d X₀ (fun X => Q h d f x a X / ∑ Y ∈ environment ρ d X₀, Q h d f x a Y) l ε (1 / (n : ℝ) ^ A) := by
  obtain ⟨δ, d0, H⟩ := BallsRows.disjoint_tilt hη hf x₁ l A hε
  obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 (H.and (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ))))
  refine ⟨n₀, fun n d hn d1 d2 G _ ρ hρ X₀ h₀ x a hx => ?_⟩
  have K1 : 1 ≤ width n := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (by have := (H n hn).2; simp only [Function.comp] at this; linarith) _)
  have hρ' : ∀ g, 1 ≤ BallsRows.size ρ g ∧ BallsRows.size ρ g ≤ _root_.BallsTilt.size n + 1 := fun g => by
    have e : BallsRows.size ρ g = #{i | ρ i = some g} := rfl
    have e' : _root_.BallsTilt.size n = width n := rfl
    rw [e, e']; rcases hρ g with h | h <;> omega
  have := (H n hn).1 d d1 d2 G ρ hρ' X₀ h₀ x a (abs_le.1 hx).1 (fun _ => 1) (fun _ _ => one_pos) (fun _ _ _ _ _ _ _ => by linarith)
  simp only [mul_one] at this
  exact conv this

end FiniteMath.Verification.BallsDisjointTilt
