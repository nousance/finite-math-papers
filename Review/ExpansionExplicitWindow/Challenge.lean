module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionExplicitWindow

open Filter Finset Module Real Topology
open scoped Classical

/-! # Explicit formulas in the three windows

There are n columns and n − j rows. A subspace W is the allowed space of one column, and
each family below is a finite set of distinct labelled subspaces. The parameter d is the
specified corank. The threshold for one column of fair signs is 2^(-(d+1)). -/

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

/-- The six-label spaces of defect two which attach one copy to a unit position of 21111. -/
def sharp (m : ℕ) : Finset (Space m) :=
  (spanned m 2).filter fun W => (active W).card = 6 ∧ gain W = 3/2

/-- Leading contributions T_n divided by c, where c is two for a square and one otherwise. -/
def leading (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  contribution (largest (n-j) d) ρ δ n + contribution (middle (n-j) d) ρ δ n +
    contribution (marked (n-j) d) ρ δ n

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

/-! ## Forcing one zero in a nonbinary direction -/

/-- The fibres of B are the blocks. All signs in a block agree after the orientation ε. -/
def copies {k : ℕ} (B : Fin m → Fin k) (ε : Fin m → Bool) : Space m :=
  Submodule.span ℝ (Set.range fun u : Fin k → ℝ => fun i => signs ε i * u (B i))

/-- Each block attains digit 0, and digits 1 and 2 both occur. -/
def Nonbinary {k : ℕ} (B : Fin m → Fin k) (a : Fin m → Fin 3) : Prop :=
  (∀ j, ∃ i, B i = j ∧ a i = 0) ∧ (∃ i, a i = 1) ∧ ∃ i, a i = 2

/-- Adjoin the direction with entries a − 1 before the orientation. -/
def extension {k : ℕ} (B : Fin m → Fin k) (ε : Fin m → Bool) (a : Fin m → Fin 3) : Space m :=
  copies B ε ⊔ Submodule.span ℝ {fun i => signs ε i * (((a i).val:ℝ) - 1)}

/-- With t blocks on which the direction is not constant, an active label can be the only
zero with probability 2^(2-t) times the fair mass or not at all. The first case holds for a
unique middle digit, or for a single low digit opposite the middle digits of its block. -/
theorem one_zero_ratio (m k : ℕ) (B : Fin m → Fin k) (r : Fin k → Fin m) (ε : Fin m → Bool)
    (hB : ∀ j, B (r j) = j) (hε : ∀ j, ε (r j) = true) (a : Fin m → Fin 3)
    (ha : Nonbinary B a) (i : Fin m) (hi : i ∈ active (extension B ε a)) :
    let t := ((univ : Finset (Fin k)).filter fun b => ∃ l, B l = b ∧ a l ≠ 0).card
    (((univ : Finset (Fin m → Bool)).filter fun y =>
        Function.update (signs y) i 0 ∈ extension B ε a).card : ℝ) /
      (accepted (extension B ε a)).card =
      if (∀ l, a l = 1 ↔ l = i) ∨ (a i = 0 ∧ ∀ l, a l = 1 ↔ B l = B i ∧ l ≠ i)
        then 4 / 2^t else 0 := by
  sorry

/-! ## The marked factor and the crossings -/

/-- Weight of an ordinary block of size l. -/
def F (x z : ℝ) (l : ℕ) : ℝ := 2^(l-1) * x^l * z^(l-1) / l.factorial

/-- The exponent for unmarked blocks. -/
theorem ordinary_blocks (x z : ℝ) (hz : z ≠ 0) :
    HasSum (fun l => F x z (l+2)) ((exp (2*z*x) - 1 - 2*z*x) / (2*z)) := by
  sorry

/-- The two ways of marking a block, summed to a closed form. -/
theorem marked_factor (x z : ℝ) :
    ∃ s t : ℝ, HasSum (fun l => F x z (l+3) * ((l+3) * (2^(l+1) - 1))) s ∧
      HasSum (fun l => F x z (l+2) * (2^(l+2) - 2)) t ∧
      s + F x z 2 * t = x*(1+x)/2 * (exp (2*z*x) - 1)^2 := by
  sorry

/-- The adjacent monomials of P₂ cross at 2/3 and 3. Each of the three is the largest in turn. -/
theorem crossings (x : ℝ) (hx : 0 < x) :
    (4*x^4 = 6*x^5 ↔ x = 2/3) ∧ (6*x^5 = 2*x^6 ↔ x = 3) ∧
    (x < 2/3 → 6*x^5 < 4*x^4 ∧ 2*x^6 < 4*x^4) ∧
    (2/3 < x → x < 3 → 4*x^4 < 6*x^5 ∧ 2*x^6 < 6*x^5) ∧
    (3 < x → 4*x^4 < 2*x^6 ∧ 6*x^5 < 2*x^6) := by
  sorry

/-- The two error rates in the proof of Theorem 14, attained at the first two centers. -/
theorem optimal_rates (n : ℕ) (hn : 0 < n) :
    (∀ l : ℝ, min (exp l / n) (exp (-l/2)) ≤ (n:ℝ)^(-(1/3):ℝ)) ∧
    min (exp (2/3 * log n) / n) (exp (-(2/3 * log n)/2)) = (n:ℝ)^(-(1/3):ℝ) ∧
    (∀ l : ℝ, min (exp l / n) (exp (-3*l/2)) ≤ (n:ℝ)^(-(3/5):ℝ)) ∧
    min (exp (2/5 * log n) / n) (exp (-3*(2/5 * log n)/2)) = (n:ℝ)^(-(3/5):ℝ) := by
  sorry

/-! ## The sharpness example and oscillating bias -/

/-- For d = 2, no bias and nρ = (2/3) log n, the largest discarded family contributes
(8/3) n^3, the seven-label family (2/3) n^(10/3) and the six-label directions 2 n^(10/3).
All other discarded terms together are smaller than n^3. -/
theorem sharp_terms (j : ℕ) (ρ : ℕ → ℝ)
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ) * ρ n = (2/3) * log n) :
    let zero : ℕ → ℝ := fun _ => 0
    (sharp 6).card = Nat.choose 6 2 * 2 * 4 * 16 ∧
    Tendsto (fun n : ℕ => contribution (sharp (n-j)) ρ zero n / (cutoff 2 ^ n * (n:ℝ)^3))
      atTop (𝓝 (8/3)) ∧
    Tendsto (fun n : ℕ => contribution (middle (n-j) 2) ρ zero n /
      (cutoff 2 ^ n * (n:ℝ)^(10/3:ℝ))) atTop (𝓝 (2/3)) ∧
    Tendsto (fun n : ℕ => contribution (markedAt (n-j) 2 6) ρ zero n /
      (cutoff 2 ^ n * (n:ℝ)^(10/3:ℝ))) atTop (𝓝 2) ∧
    ∀ tail : Bool, Tendsto (fun n : ℕ =>
      (R tail 2 j ρ zero n - leading 2 j ρ zero n - contribution (sharp (n-j)) ρ zero n) /
        (cutoff 2 ^ n * (n:ℝ)^3)) atTop (𝓝 0) := by
  sorry

/-- At the last center, a bounded oscillating bias keeps the normalized remainder between two
positive constants without a limit. -/
theorem oscillation (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) (tail : Bool) :
    ∃ δ : ℕ → ℝ, (∃ T : ℝ, ∀ n : ℕ, (n:ℝ) * δ n^2 ≤ T) ∧
      let Q : ℕ → ℝ := fun n => R tail d j (fun n => log n / n) δ n / (cutoff d ^ n * (n:ℝ)^2)
      (∃ a b : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ Q n ∧ Q n ≤ b) ∧
      ¬ ∃ q : ℝ, Tendsto Q atTop (𝓝 q) := by
  sorry

end FiniteMath.Verification.ExpansionExplicitWindow
