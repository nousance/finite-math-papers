module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.BallsNormalProof.Normal
public import Review.BallsNormalProof.Covariance

@[expose] public section

/-! # A Gaussian comparison for a few line scores

Companion to Paper 8, Rank distance in regular binary matrices, the lemma on joint upper tails of
the normalized scores. A table has n rows, n columns and exactly d ones on every line, and is
chosen uniformly, with p = d/n between eta and 1 - eta. An index is a set of h rows or of h
columns. Its score sums f(number of ones on the index) over the n positions, for a fixed
function f that is not affine on 0, ..., h. After removing the best affine approximation and
dividing by its error tau, the scores of any fixed number of indices are compared with a
centered Gaussian family. -/

noncomputable section
namespace FiniteMath.Verification.BallsNormal
open Finset
open scoped Classical

open MeasureTheory

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

/-- The probability of an event for a uniform table. -/
def pr (n d : ℕ) (E : Table n → Prop) : ℝ := (#{X ∈ tables n d | E X} : ℝ) / #(tables n d)

/-- The mean of F(B) for B binomial with parameters h and p. -/
def mean (h : ℕ) (p : ℝ) (F : ℕ → ℝ) : ℝ := ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * F t

/-- The slope beta = Cov(f(B), B) / (h p (1 - p)). -/
def slope (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  mean h p (fun t => (f t - mean h p f) * (t - h * p)) / (h * (p * (1 - p)))

/-- The distance tau of f from the affine functions, see `tau_least`. -/
def tau (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (mean h p fun t => (f t - mean h p f - slope h p f * (t - h * p)) ^ 2)

/-- The normalized residual g, as a function of the number t of ones. -/
def residual (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (f t - mean h p f - slope h p f * (t - h * p)) / tau h p f

/-- The entry at line i and position j. An index is a pair of a side and a set of lines, and the
side `true` means rows, the side `false` columns. -/
def entry {n : ℕ} (X : Table n) (side : Bool) (i j : Fin n) : Bool := if side then X i j else X j i

/-- The number of ones at position j on the lines of the index I. -/
def ones {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I.2 | entry X I.1 i j = true}

/-- The normalized score W of the index I. -/
def score {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ j, residual h p f (ones X I j)

/-- The standardized bit (b - p) / sqrt(p (1 - p)). -/
def bit (p : ℝ) (b : Prop) : ℝ := if b then Real.sqrt ((1 - p) / p) else -Real.sqrt (p / (1 - p))

/-- The coefficient q_j of a product of j standardized bits in the expansion of g: the mean of g
times the product of the first j bits, for h independent bits. Words are given by their supports. -/
def coefficient (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ x : Finset (Fin h), (∏ i, if i ∈ x then p else 1 - p) * residual h p f #x *
    ∏ i with i.val < j, bit p (i ∈ x)

/-- The Gaussian variable of the index I: the sum of q_j xi_A over the subsets A of I with j ≥ 2
elements, for independent standard normal variables xi_A on each side. -/
def field {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (ξ : Bool × Finset (Fin n) → ℝ) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ A ∈ I.2.powerset with 2 ≤ #A, coefficient h p f #A * ξ (I.1, A)

/-- The law of the independent standard normal variables. -/
def normal (n : ℕ) : Measure (Bool × Finset (Fin n) → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1

/-- f is not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

/-- tau^2 is the minimum of E (f(B) - a - b B)^2 over a and b. -/
theorem tau_least {h : ℕ} {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (h0 : 0 < h) (f : ℕ → ℝ) :
    IsLeast {v : ℝ | ∃ a b : ℝ, v = mean h p fun t => (f t - a - b * t) ^ 2} (tau h p f ^ 2) := _root_.BallsNormal.tau_least p0 p1 h0 f

/-- On a regular table the linear term cancels: S = n mu + tau W. -/
theorem score_linear {n d h : ℕ} {f : ℕ → ℝ} (hn : 0 < n) (hd : 0 < d) (hdn : d < n) (hf : Nonaffine h f)
    {X : Table n} (hX : Regular X d) (I : Bool × Finset (Fin n)) (hI : #I.2 = h) :
    ∑ j, f (ones X I j) = n * mean h (d / n) f + tau h (d / n) f * score h (d / n) f X I := _root_.BallsNormal.linear hn hd hdn hf hX I hI

/-- The coefficients are normalized: the sum of binom(h, j) q_j^2 is one. -/
theorem unit_variance {h : ℕ} {p : ℝ} {f : ℕ → ℝ} (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) :
    ∑ j ∈ Icc 2 h, (h.choose j : ℝ) * coefficient h p f j ^ 2 = 1 := by
  have b1 : @mean = @_root_.BallsNormal.bern := rfl
  have b2 : @slope = @_root_.BallsNormal.slope := by funext h p f; simp only [slope, _root_.BallsNormal.slope, b1]
  have b3 : @tau = @_root_.BallsNormal.tau := by funext h p f; simp only [tau, _root_.BallsNormal.tau, b1, b2]
  have b4 : @residual = @_root_.BallsNormal.res := by funext h p f t; simp only [residual, _root_.BallsNormal.res, b1, b2, b3]
  have b5 : @bit = @_root_.BallsNormal.bit := rfl
  have b6 : @coefficient = fun h p f j => _root_.BallsNormal.coef h p (_root_.BallsNormal.res h p f) j := by
    funext h p f j; simp only [coefficient, _root_.BallsNormal.coef, _root_.BallsNormal.lam, _root_.BallsNormal.chi, b4, b5]
    congr!
  simp only [b6]
  exact _root_.BallsNormal.unit_variance p0 p1 hf

/-- The covariance of two Gaussian variables is rho_l = sum of binom(l, j) q_j^2 for indices on one
side with l common lines, and zero for indices on opposite sides. -/
theorem covariance {n h : ℕ} {p : ℝ} {f : ℕ → ℝ} (I J : Bool × Finset (Fin n)) :
    ∫ ξ, field h p f ξ I * field h p f ξ J ∂(normal n) =
      if I.1 = J.1 then ∑ j ∈ Icc 2 #(I.2 ∩ J.2), (#(I.2 ∩ J.2)).choose j * coefficient h p f j ^ 2 else 0 := by
  have b1 : @mean = @_root_.BallsNormal.bern := rfl
  have b2 : @slope = @_root_.BallsNormal.slope := by funext h p f; simp only [slope, _root_.BallsNormal.slope, b1]
  have b3 : @tau = @_root_.BallsNormal.tau := by funext h p f; simp only [tau, _root_.BallsNormal.tau, b1, b2]
  have b4 : @residual = @_root_.BallsNormal.res := by funext h p f t; simp only [residual, _root_.BallsNormal.res, b1, b2, b3]
  have b5 : @bit = @_root_.BallsNormal.bit := rfl
  have b6 : @coefficient = fun h p f j => _root_.BallsNormal.coef h p (_root_.BallsNormal.res h p f) j := by
    funext h p f j; simp only [coefficient, _root_.BallsNormal.coef, _root_.BallsNormal.lam, _root_.BallsNormal.chi, b4, b5]
    congr!
  have b7 : ∀ m, @field m = @_root_.BallsNormal.field m := by
    intro m; funext h p f ξ I; simp only [field, _root_.BallsNormal.field, b6]
  have b8 : ∀ m, normal m = _root_.BallsNormal.gauss (Bool × Finset (Fin m)) := fun _ => rfl
  simp only [b6, b7, b8]
  exact _root_.BallsNormal.covariance I J

/-- Joint upper tails of T linear combinations, with coefficients at most B, of the scores W/sqrt(n)
of k indices. They lie between the Gaussian probabilities with thresholds shifted by C/sqrt(n) up
and down, up to a factor 1 + o(1) and an additive error O_D(n^(-D)), uniformly in the degree, the
indices, the coefficients and all real thresholds t. -/
theorem normal_tail {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) (h k T : ℕ) {f : ℕ → ℝ} (hf : Nonaffine h f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n →
      η * n ≤ d → d ≤ (1 - η) * n → (tables n d).Nonempty →
        ∀ L : Fin k → Bool × Finset (Fin n), (∀ i, #(L i).2 = h) →
          ∀ c : Fin T → Fin k → ℝ, (∀ a i, |c a i| ≤ B) → ∀ t : Fin T → ℝ,
            pr n d (fun X => ∀ a, t a < ∑ i, c a i * (score h (d / n) f X (L i) / Real.sqrt n)) ≤
              (1 + ε) * (normal n).real
                {ξ | ∀ a, t a - C / Real.sqrt n < ∑ i, c a i * field h (d / n) f ξ (L i)} + K / (n : ℝ) ^ D ∧
            (normal n).real
                {ξ | ∀ a, t a + C / Real.sqrt n < ∑ i, c a i * field h (d / n) f ξ (L i)} ≤
              (1 + ε) * pr n d (fun X => ∀ a, t a < ∑ i, c a i * (score h (d / n) f X (L i) / Real.sqrt n)) +
                K / (n : ℝ) ^ D := by
  have b1 : @mean = @_root_.BallsNormal.bern := rfl
  have b2 : @slope = @_root_.BallsNormal.slope := by funext h p f; simp only [slope, _root_.BallsNormal.slope, b1]
  have b3 : @tau = @_root_.BallsNormal.tau := by funext h p f; simp only [tau, _root_.BallsNormal.tau, b1, b2]
  have b4 : @residual = @_root_.BallsNormal.res := by funext h p f t; simp only [residual, _root_.BallsNormal.res, b1, b2, b3]
  have b5 : @bit = @_root_.BallsNormal.bit := rfl
  have b6 : @coefficient = fun h p f j => _root_.BallsNormal.coef h p (_root_.BallsNormal.res h p f) j := by
    funext h p f j; simp only [coefficient, _root_.BallsNormal.coef, _root_.BallsNormal.lam, _root_.BallsNormal.chi, b4, b5]
    congr!
  have b7 : ∀ m, @field m = @_root_.BallsNormal.field m := by
    intro m; funext h p f ξ I; simp only [field, _root_.BallsNormal.field, b6]
  have b8 : ∀ m, normal m = _root_.BallsNormal.gauss (Bool × Finset (Fin m)) := fun _ => rfl
  have b9 : ∀ m, @ones m = @_root_.BallsNormal.ones m := fun _ => rfl
  have b10 : ∀ m, @score m = @_root_.BallsNormal.score m := by
    intro m; funext h p f X I; simp only [score, _root_.BallsNormal.score, b4, b9]
  have b11 : @pr = @_root_.BallsNormal.prob := rfl
  simp only [b7, b8, b10, b11]
  exact _root_.BallsNormal.normal hη hB h k T hf

end FiniteMath.Verification.BallsNormal
