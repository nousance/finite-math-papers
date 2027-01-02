module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.BallsSliceProof.Conditional

@[expose] public section

/-! # The normal comparison in one environment

Companion to Paper 8, Rank distance in regular binary matrices, the lemma on the variances given
the group totals. The rows of a table are divided into groups of size K or K + 1 with
K = ceil((log n)^(2/3)), except for some rows set aside. The environment fixes the rows set aside
and the number of ones of every column in every group. In every environment that passes the
frequency test, the joint upper tails of (W_I - M_I)/sqrt(n) for one or two indices are compared
with a centered Gaussian pair whose covariances differ from those of the unconditioned scores,
rho_l for l common rows, by o(1/log n). Here M_I is the conditional mean of the score W_I, see the
folder BallsEnvironment. The columns are covered by transposing the table. -/

noncomputable section
namespace FiniteMath.Verification.BallsConditional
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

/-- The distance tau of f from the affine functions, see `tau_least` in the folder BallsNormal. -/
def tau (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (mean h p fun t => (f t - mean h p f - slope h p f * (t - h * p)) ^ 2)

/-- The normalized residual g, as a function of the number t of ones. -/
def residual (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (f t - mean h p f - slope h p f * (t - h * p)) / tau h p f

/-- The standardized bit (b - p) / sqrt(p (1 - p)). -/
def bit (p : ℝ) (b : Prop) : ℝ := if b then Real.sqrt ((1 - p) / p) else -Real.sqrt (p / (1 - p))

/-- The coefficient q_j of a product of j standardized bits in the expansion of g: the mean of g
times the product of the first j bits, for h independent bits. Words are given by their supports. -/
def coefficient (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ x : Finset (Fin h), (∏ i, if i ∈ x then p else 1 - p) * residual h p f #x *
    ∏ i with i.val < j, bit p (i ∈ x)

/-- The covariance rho_l = sum over 2 ≤ j ≤ l of binom(l, j) q_j^2. -/
def rho (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (l : ℕ) : ℝ := ∑ j ∈ Icc 2 l, (l.choose j : ℝ) * coefficient h p f j ^ 2

/-- f is not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

/-- The normalized score W of a set I of rows. -/
def score {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Finset (Fin n)) : ℝ :=
  ∑ j, residual h p f #{i ∈ I | X i j = true}

variable {n : ℕ} {G : Type}

/-- The groups: g i is the group of the row i, and `none` for a row that is set aside. This is the
number of rows in the group a. -/
def size (g : Fin n → Option G) (a : G) : ℕ := #{i | g i = some a}

/-- The number of ones of the column j in the group a. -/
def total (g : Fin n → Option G) (X : Table n) (a : G) (j : Fin n) : ℕ := #{i | g i = some a ∧ X i j = true}

/-- K = ceil((log n)^(2/3)). -/
def width (n : ℕ) : ℕ := ⌈Real.log n ^ (2 / 3 : ℝ)⌉₊

/-- All groups have size K or K + 1. There is no condition on the rows set aside. -/
def Grouped (K : ℕ) (g : Fin n → Option G) : Prop := ∀ a, size g a = K ∨ size g a = K + 1

/-- The tables agree on the rows set aside and in the totals of each column in each group. -/
def Same (g : Fin n → Option G) (X Y : Table n) : Prop :=
  (∀ i, g i = none → X i = Y i) ∧ ∀ a j, total g X a j = total g Y a j

/-- The environment of X₀: the regular tables with the same data. -/
def environment (g : Fin n → Option G) (d : ℕ) (X₀ : Table n) : Finset (Table n) := {X ∈ tables n d | Same g X₀ X}

/-- The indices: the sets of h rows that are not set aside. -/
def indices (g : Fin n → Option G) (h : ℕ) : Finset (Finset (Fin n)) := {I | #I = h ∧ ∀ i ∈ I, g i ≠ none}

/-- I and J have the same profile: equally many rows in each group (and among the rows set aside). -/
def Alike (g : Fin n → Option G) (I J : Finset (Fin n)) : Prop := ∀ o, #{i ∈ I | g i = o} = #{i ∈ J | g i = o}

/-- The profile average M of the index I. -/
def average (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (g : Fin n → Option G) (X : Table n) (I : Finset (Fin n)) : ℝ :=
  (∑ J with Alike g I J, score h p f X J) / #{J | Alike g I J}

/-- The frequency test: in any at most 2 h groups, every tuple t of column totals has frequency
within n^(-1/8) of the product of the binomial probabilities. -/
def Frequent (h : ℕ) (p : ℝ) (g : Fin n → Option G) (X : Table n) : Prop :=
  ∀ F : Finset G, #F ≤ 2 * h → ∀ t : G → ℕ,
    |(#{j | ∀ a ∈ F, total g X a j = t a} : ℝ) / n -
      ∏ a ∈ F, ((size g a).choose (t a) : ℝ) * p ^ t a * (1 - p) ^ (size g a - t a)| ≤ (n : ℝ) ^ (-(1 / 8) : ℝ)

/-- The conditional probability of an event for a uniform table in the environment of X₀. -/
def given (g : Fin n → Option G) (d : ℕ) (X₀ : Table n) (E : Table n → Prop) : ℝ :=
  (#{X ∈ environment g d X₀ | E X} : ℝ) / #(environment g d X₀)

/-- The law of m independent standard normal variables. The variables sum of v k * ξ k and sum of
w k * ξ k are centered normal with covariance sum of v k * w k. -/
def normal (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1

section bridge
variable [Fintype G]
lemma res_eq : @residual = @_root_.BallsNormal.res := by
  have b1 : @mean = @_root_.BallsNormal.bern := rfl
  have b2 : @slope = @_root_.BallsNormal.slope := by funext h p f; simp only [slope, _root_.BallsNormal.slope, b1]
  have b3 : @tau = @_root_.BallsNormal.tau := by funext h p f; simp only [tau, _root_.BallsNormal.tau, b1, b2]
  funext h p f t; simp only [residual, _root_.BallsNormal.res, b1, b2, b3]
lemma score_eq (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Finset (Fin n)) : score h p f X I = _root_.BallsGroup.W h p f X I := by
  unfold score _root_.BallsGroup.W; rw [res_eq]
lemma avg_eq (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (g : Fin n → Option G) (X : Table n) (I : Finset (Fin n)) :
    average h p f g X I = _root_.BallsGroup.M h p f g X I := by
  unfold average _root_.BallsGroup.M; simp only [score_eq]; rfl
lemma env_eq (g : Fin n → Option G) (d : ℕ) (X₀ : Table n) : environment g d X₀ = _root_.BallsGroup.env g d X₀ := by
  unfold environment _root_.BallsGroup.env; congr!
lemma pr_le {d : ℕ} {E F : Table n → Prop} (h : ∀ X, E X → F X) : pr n d E ≤ _root_.BallsNormal.prob n d F := by
  unfold pr _root_.BallsNormal.prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨h1, h X h2⟩
end bridge
lemma rho_eq (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (l : ℕ) : rho h p f l = _root_.BallsGumbel.rho h p f l := by
  have b6 : @coefficient = fun h p f j => _root_.BallsNormal.coef h p (_root_.BallsNormal.res h p f) j := by
    funext h p f j; simp only [coefficient, _root_.BallsNormal.coef, _root_.BallsNormal.lam, _root_.BallsNormal.chi, res_eq]
    congr!
  unfold rho _root_.BallsGumbel.rho; rw [b6]

/-- For any fixed D and eps and all large n, uniformly in the degree, the groups, the rows set aside
and the environments passing the frequency test: for any two indices, possibly equal, there is a
centered Gaussian pair (given by linear forms v 0, v 1 in independent standard normal variables)
with covariances within eps / log n of rho, such that the joint upper tails of any finite number of
linear combinations, with coefficients at most B, of the two variables (W - M)/sqrt(n) lie between
the Gaussian probabilities with thresholds shifted by n^(-1/2 + eps) up and down, up to a factor
1 + eps and an additive error n^(-D). The first event has weak and the second strict inequalities,
so both kinds are covered. -/
theorem conditional_normal {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) (h D : ℕ) {f : ℕ → ℝ} (hf : Nonaffine h f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (g : Fin n → Option G),
      Grouped (width n) g → ∀ X₀ ∈ tables n d, Frequent h (d / n) g X₀ →
        ∀ L : Fin 2 → Finset (Fin n), (∀ i, L i ∈ indices g h) → ∃ (m : ℕ) (v : Fin 2 → Fin m → ℝ),
          (∀ i j, |∑ k, v i k * v j k - rho h (d / n) f #(L i ∩ L j)| ≤ ε / Real.log n) ∧
          ∀ (T : Type) [Fintype T] (c : T → Fin 2 → ℝ), (∀ a i, |c a i| ≤ B) → ∀ t : T → ℝ,
            given g d X₀ (fun X => ∀ a, t a ≤ ∑ i, c a i * ((score h (d / n) f X (L i) - average h (d / n) f g X₀ (L i)) / Real.sqrt n)) ≤
              (1 + ε) * (normal m).real {ξ | ∀ a, t a - (n : ℝ) ^ (-(1 / 2) + ε) < ∑ i, c a i * ∑ k, v i k * ξ k} + 1 / (n : ℝ) ^ D ∧
            (normal m).real {ξ | ∀ a, t a + (n : ℝ) ^ (-(1 / 2) + ε) < ∑ i, c a i * ∑ k, v i k * ξ k} ≤
              (1 + ε) * given g d X₀ (fun X => ∀ a, t a < ∑ i, c a i * ((score h (d / n) f X (L i) - average h (d / n) f g X₀ (L i)) / Real.sqrt n)) +
                1 / (n : ℝ) ^ D := by
  obtain ⟨n₀, H⟩ := _root_.BallsSlice.conditional hη hB h D hf hε
  refine ⟨n₀, fun n d hn d1 d2 G _ g hg X₀ h₀ ft L hL => ?_⟩
  have ft' : _root_.BallsGroup.Frequent h (d / n) g X₀ := by
    intro F hF t
    have := ft F hF t
    convert this
    all_goals rfl
  obtain ⟨m, v, h1, h2⟩ := H n d hn d1 d2 G g hg X₀ h₀ ft' L hL
  refine ⟨m, v, fun i j => by rw [rho_eq]; exact h1 i j, fun T _ c hc t => ?_⟩
  have := h2 T c hc t
  unfold given
  simp only [score_eq, avg_eq, env_eq]
  exact this

end FiniteMath.Verification.BallsConditional
