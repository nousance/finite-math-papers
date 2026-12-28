module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Explicit constants for the finite expansion

The rates below hold for all sufficiently large sizes. The size from which they hold is
not specified. Throughout z = 2^(-44). -/

noncomputable section
namespace FiniteMath.Verification.ExpansionExplicit

open Filter Finset Matrix Module
open scoped Classical

/-! ## Laws and matrices -/

/-- The letters 0, 1, 2 stand for the entries 0, +1, −1. -/
def value : Fin 3 → ℤ := ![0, 1, -1]

/-- Zero has probability ρ and the signs have conditional bias δ. -/
def law (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

variable {m l : ℕ}

/-- The matrix with m rows whose l columns are the words x j. -/
def entries (x : Fin l → Fin m → Fin 3) : Matrix (Fin m) (Fin l) ℤ :=
  Matrix.of fun i j => value (x j i)

/-- Probability of an event for independent entries with letter probabilities w. -/
def prob (w : Fin 3 → ℝ) (E : Matrix (Fin m) (Fin l) ℤ → Prop) : ℝ :=
  ∑ x : Fin l → Fin m → Fin 3, if E (entries x) then ∏ j, ∏ i, w (x j i) else 0

/-- The rank over the reals. -/
def rank {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) : ℕ := (A.map (Int.castRingHom ℝ)).rank

/-- The entry bounds of Lemma 4. -/
def Moderate (r p b : ℝ) : Prop :=
  0 ≤ r ∧ 1/4 ≤ p ∧ 1/4 ≤ b ∧ r ≤ 3/5 ∧ p ≤ 3/5 ∧ b ≤ 3/5 ∧ r + p + b = 1

/-- The entries of v generate the integers modulo q. -/
def Primitive (q : ℕ) (v : Fin m → ℤ) : Prop := ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1

def Annihilates (q : ℕ) (v : Fin m → ℤ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j

/-- Probability that a new column is annihilated by v modulo q. -/
def zeroMass (w : Fin 3 → ℝ) (q : ℕ) (v : Fin m → ℤ) : ℝ :=
  ∑ y : Fin m → Fin 3, if (q : ℤ) ∣ ∑ i, v i * value (y i) then ∏ i, w (y i) else 0

/-- Squared distance to the nearest integer, summed over the entries of v/q. -/
def separation (q : ℕ) (v : Fin m → ℤ) : ℝ :=
  ∑ i, |(v i : ℝ)/q - round ((v i : ℝ)/q)|^2

/-- The least positive integer clearing all coordinates in the column lattice is at
least x. On full row rank this integer is the exponent of the cokernel. -/
def ExponentAtLeast (x : ℝ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  ∀ h : ℕ, 0 < h → (∀ i : Fin m, ∃ u : Fin l → ℤ, A *ᵥ u = Pi.single i (h : ℤ)) → x ≤ h

/-- No zero column and no two columns equal up to sign. -/
def ColumnFree (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  (∀ j, A.col j ≠ 0) ∧ ∀ i j, i ≠ j → A.col i ≠ A.col j ∧ A.col i ≠ -A.col j

/-- Rank at most t, with no nonzero relation on at most s rows or at most s columns. -/
def Unbordered (t s : ℕ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  rank A ≤ t ∧
    (∀ I : Finset (Fin m), I.card ≤ s → I.card ≤ rank (A.submatrix (fun i : ↥I => i.val) id)) ∧
    ∀ J : Finset (Fin l), J.card ≤ s → J.card ≤ rank (A.submatrix id (fun j : ↥J => j.val))

/-- Rank at most t, with every set of at most as rows of defect below a and every set of
at most bs columns of defect below b. -/
def Unlocalized (t a b s : ℕ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  rank A ≤ t ∧
    (∀ I : Finset (Fin m), I.card ≤ a*s →
      I.card < rank (A.submatrix (fun i : ↥I => i.val) id) + a) ∧
    ∀ J : Finset (Fin l), J.card ≤ b*s →
      J.card < rank (A.submatrix id (fun j : ↥J => j.val)) + b

/-! ## The choices of parameters -/

/-- The two restrictions on β = 2^(-24), the free proportion for c₀ = 2^(-36) and the
limiting exponent at the end of the proof of Lemma 4. -/
theorem modular_choices :
    2 * (1/2^24) * Real.pi^2 ≤ 1/4 ∧
    2 * (1/2^24) * Real.pi^2 * (96^2 * 16) ≤ Real.log 2 ∧
    (1/2^36) / (-Real.log (1 - (1/2^24)/4)) ≤ 1/1024 ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1/1024 →
      1/2^36 + 2 * Real.binEntropy x + x * Real.log 16 + (1-x) * Real.log (3/4) < -1/8 := by
  sorry

/-- The parameters Q₀ = 512, α = 1/512, c₃ = 2^(-30) and c₂ = 2^(-40). -/
theorem metric_choices :
    (1/2^30 : ℝ) ≤ (1/512) / 512^2 ∧
    Real.binEntropy (1/512) + 1/512 * Real.log 512 + Real.log (3/5) < -1/4 ∧
    16 * Real.exp 1 * (1/512 + 2 * √(1/2^30)) < 1/4 ∧
    (1/2^40 : ℝ) < (1/2^30) / 8 := by
  sorry

/-! ## The arithmetic estimates -/

/-- Lemma 4 with c₀ = 2^(-36). -/
theorem modular_exponent :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m+1 → ∀ r p b : ℝ, Moderate r p b →
      prob (m := m) (l := l) ![r,p,b] (fun A => rank A = m ∧ ∃ q : ℕ, 2 ≤ q ∧ ∃ v : Fin m → ℤ,
        Primitive q v ∧ Annihilates q v A ∧
          max (16/(q:ℝ)) (Real.exp (-(1/2^36 * m))) < zeroMass ![r,p,b] q v) ≤
        Real.exp (-(1/16 * m)) := by
  sorry

/-- Rational rank failure of a square under the same entry bounds, with exponent c₀/2. -/
theorem rational_rank :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ, Moderate r p b →
      prob (m := m) (l := m) ![r,p,b] (fun A => rank A < m) ≤ Real.exp (-(1/2^37 * m)) := by
  sorry

/-- The separation (5.1) with c₂ = 2^(-40) and c₃ = 2^(-30). -/
theorem separation_constants :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ, Moderate r p b →
      prob (m := m) (l := m+1) ![r,p,b] (fun A => rank A = m ∧ ∃ q : ℕ, 3 ≤ q ∧
        (q : ℝ) ≤ Real.exp (1/2^40 * m) ∧ ∃ v : Fin m → ℤ,
          Primitive q v ∧ Annihilates q v A ∧ separation q v < 1/2^30 * m) ≤
        Real.exp (-(1/32 * m)) := by
  sorry

/-- Theorem 3 with exponent min(κ/4, 2^(-43)). -/
theorem exponent_tail : ∀ T κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → m*δ^2 ≤ T →
      prob (m := m) (l := m+1) (law ρ δ)
        (fun A => rank A = m ∧ ExponentAtLeast (Real.exp (κ*m)) A) ≤
        Real.exp (-(min (κ/4) (1/2^43) * m)) := by
  sorry

/-! ## Squares and rectangles without small relations -/

/-- Lemma 7 at every base above exp(-2z)/2. -/
theorem pair_free : ∀ T C : ℝ, 1/2 * Real.exp (-(1/2^43)) < C → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → n*δ^2 ≤ T →
      prob (m := n) (l := n) (law ρ δ)
        (fun A => rank A < n ∧ ColumnFree A ∧ ColumnFree Aᵀ) ≤ C^n := by
  sorry

/-- The unbordered case of Lemma 8 at every base above 2^(1-a-b) exp(-2z). -/
theorem two_sides : ∀ a b : ℕ, 0 < a → 0 < b → ∀ T C : ℝ,
    (1/2)^(a+b-1) * Real.exp (-(1/2^43)) < C → ∃ s : ℕ, 2 ≤ s ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → t*δ^2 ≤ T →
      prob (m := t+a) (l := t+b) (law ρ δ) (Unbordered t s) ≤ C^t := by
  sorry

/-- Lemma 9 keeps the same relative saving. -/
theorem localization : ∀ a b : ℕ, 0 < a → 0 < b → ∀ T C : ℝ,
    (1/2)^(a+b-1) * Real.exp (-(1/2^43)) < C → ∃ s : ℕ, 2 ≤ s ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → t*δ^2 ≤ T →
      prob (m := t+a) (l := t+b) (law ρ δ) (Unlocalized t a b s) ≤ C^t := by
  sorry

/-! ## Theorem 1 -/

/-- The proportion of sign matrices of order n whose real rank satisfies P. -/
def signProbability (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (((univ : Finset (Fin n → Fin n → Bool)).filter fun x =>
    P (Matrix.of fun i j => if x i j then (1 : ℝ) else -1).rank).card : ℝ) / 2^(n*n)

/-- The first formula of Theorem 1 with γ = exp(-z)/2, for singularity and for corank one. -/
theorem singularity : ∀ᶠ n : ℕ in atTop,
    |signProbability n (fun r => r < n) - 4 * n.choose 2 * (1/2)^n| ≤
      (1/2 * Real.exp (-(1/2^44)))^n ∧
    |signProbability n (fun r => r = n-1) - 4 * n.choose 2 * (1/2)^n| ≤
      (1/2 * Real.exp (-(1/2^44)))^n := by
  sorry

/-- The same remainder for the ternary laws, with the two signed-pair probabilities. -/
theorem law_singularity : ∀ T : ℝ, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → n*δ^2 ≤ T →
      let p := ρ^2 + (1-ρ)^2 * (1/2 + 2*δ^2)
      let q := ρ^2 + (1-ρ)^2 * (1/2 - 2*δ^2)
      |prob (m := n) (l := n) (law ρ δ) (fun A => rank A < n) - 2 * n.choose 2 * (p^n + q^n)| ≤
        (1/2 * Real.exp (-(1/2^44)))^n ∧
      |prob (m := n) (l := n) (law ρ δ) (fun A => rank A = n-1) -
          2 * n.choose 2 * (p^n + q^n)| ≤ (1/2 * Real.exp (-(1/2^44)))^n := by
  sorry

def largerTerms (n : ℕ) : ℝ :=
  (24 * n.choose 4 + 8 * n.choose 3) * (1/4)^n +
  (480 * n.choose 6 + 320 * n.choose 5) * (3/16)^n +
  (3584 * n.choose 8 + 2688 * n.choose 7 + 960 * n.choose 6) * (5/32)^n +
  (4480 * n.choose 8 + 8960 * n.choose 7) * (9/64)^n +
  (23040 * n.choose 10 + 18432 * n.choose 9) * (35/256)^n

/-- The sixth polynomial for corank at least two. -/
def tailCoefficient (n : ℕ) : ℝ :=
  53760 * n.choose 8 + 6720 * n.choose 7 + 4800 * n.choose 6 - 1440 * n.choose 5 -
    96 * n.choose 4

/-- The sixth polynomial for exact corank two. -/
def pointCoefficient (n : ℕ) : ℝ :=
  53760 * n.choose 8 + 6720 * n.choose 7 + 4560 * n.choose 6 - 1600 * n.choose 5 -
    112 * n.choose 4

/-- The second formula of Theorem 1 with θ = exp(-z)/8. -/
theorem corank_two : ∀ᶠ n : ℕ in atTop,
    |signProbability n (fun r => r+2 ≤ n) - (largerTerms n + tailCoefficient n * (1/8)^n)| ≤
      (1/8 * Real.exp (-(1/2^44)))^n ∧
    |signProbability n (fun r => r+2 = n) - (largerTerms n + pointCoefficient n * (1/8)^n)| ≤
      (1/8 * Real.exp (-(1/2^44)))^n := by
  sorry

/-! ## Theorem 2 -/

/-- The allowed column space V is the orthogonal complement of the relation space, so the
relation dimension d is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

/-- Mass of V under fair signs. -/
def fairMass (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-- A coordinate is active if some relation involves it. -/
def activeLabels (V : Space m) : Finset (Fin m) := univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- V is spanned by its grid points, has codimension at least k and fair mass at least B.
The grid is ternary for D true and consists of the sign vectors for D false. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧ B ≤ fairMass V

/-- Every admissible space once, with the weights of the inclusion recursion. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧ ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if (fun i => (value (y i) : ℝ)) ∈ V then ∏ i, law ρ δ (y i) else 0

/-- The finite sum for m labels, relation dimension at least k and l trials. -/
def Represents (D : Bool) (B : ℝ) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m k : ℕ,
    (∃ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w) ∧
    ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w →
      ∀ (l : ℕ) (ρ δ : ℝ), Z m k l ρ δ = ∑ V ∈ L, w V * mass ρ δ V ^ l

/-- The largest length whose central binomial fraction is at least 2^(-j). -/
def ell (j : ℕ) : ℕ := sSup {s : ℕ | 1 ≤ s ∧ (1/2:ℝ)^j ≤ (s.choose (s/2) : ℝ) / 2^s}

/-- D_* = max d ell_(n+1-d) over 1 ≤ d ≤ n, for n = a+b. -/
def supportBound (n : ℕ) : ℕ := (Icc 1 n).sup fun d => d * ell (n+1-d)

/-- Fair masses in [B/2, B) use at most D_* active coordinates and are at most
B - 2^(-D_*). Here B = 2^(1-a-b). -/
theorem mass_gap : ∀ a b : ℕ, 0 < a → 0 < b → ∀ (m : ℕ) (V : Space m),
    a+b ≤ supportBound (a+b) ∧
    ((1/2)^(a+b) ≤ fairMass V → (activeLabels V).card ≤ supportBound (a+b)) ∧
    ((1/2)^(a+b) ≤ fairMass V → fairMass V < (1/2)^(a+b-1) →
      fairMass V ≤ (1/2)^(a+b-1) - (1/2)^supportBound (a+b)) := by
  sorry

/-- The sharper count for a = b = 2 and at least two relations. -/
theorem sixteen_labels : ∀ (m : ℕ) (V : Space m), finrank ℝ V + 2 ≤ m →
    (127/1024 ≤ fairMass V → (activeLabels V).card ≤ 16) ∧
    (fairMass V < 1/8 → fairMass V ≤ 1/8 - 1/2^16) := by
  sorry

/-- Theorem 2 with θ = B exp(-min(z, 2^(-D_*))). -/
theorem expansion : ∀ a b : ℕ, 0 < a → 0 < b → ∀ D : Bool,
    let B := (1/2:ℝ)^(a+b-1)
    let θ := B * Real.exp (-min (1/2^44) ((1/2)^supportBound (a+b)))
    ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D B Z ∧
      ∀ T : ℝ, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ →
        ((t+b:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
        let m := t+a
        let n := t+b
        let Z₀ := Z m a n ρ δ + Z n b m ρ δ
        let Z₁ := Z m (a+1) n ρ δ + Z n (b+1) m ρ δ
        |prob (m := m) (l := n) (law ρ δ) (fun A => rank A ≤ t) - Z₀| ≤ θ^n ∧
        |prob (m := m) (l := n) (law ρ δ) (fun A => rank A = t) - (Z₀ - Z₁)| ≤ θ^n := by
  sorry

end FiniteMath.Verification.ExpansionExplicit
