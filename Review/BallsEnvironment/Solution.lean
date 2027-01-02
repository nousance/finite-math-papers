module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.BallsGroupsProof.Answer

@[expose] public section

/-! # Environments of groups of rows

Companion to Paper 8, Rank distance in regular binary matrices, the Section on making groups of
rows independent. A table has n rows, n columns and exactly d ones on every line, and is chosen
uniformly, with p = d/n between eta and 1 - eta. Some rows are set aside and the others are divided
into groups of size K or K + 1, for K the least integer at least (log n)^(2/3). The environment of a
table fixes the rows set aside and the number of ones of each column in each group. The profile
average of the scores of an index is the conditional mean of its score. The frequency test fails
with probability at most exp(-n^(3/4 - o(1))), and the largest profile average is o(sqrt(n log n))
in probability. The scores are the normalized residuals of the folder BallsNormal. -/

noncomputable section
namespace FiniteMath.Verification.BallsEnvironment
open Finset
open scoped Classical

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

/-- f is not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

/-- The table seen from the side `true` of the rows or the side `false` of the columns. -/
def view {n : ℕ} (side : Bool) (X : Table n) : Table n := if side then X else fun i j => X j i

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

/-- H: the largest absolute value of a profile average. -/
def largest (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (g : Fin n → Option G) (X : Table n) : ℝ :=
  ⨆ I : indices g h, |average h p f g X I|

/-- The frequency test: in any at most 2 h groups, every tuple t of column totals has frequency
within n^(-1/8) of the product of the binomial probabilities. -/
def Frequent (h : ℕ) (p : ℝ) (g : Fin n → Option G) (X : Table n) : Prop :=
  ∀ F : Finset G, #F ≤ 2 * h → ∀ t : G → ℕ,
    |(#{j | ∀ a ∈ F, total g X a j = t a} : ℝ) / n -
      ∏ a ∈ F, ((size g a).choose (t a) : ℝ) * p ^ t a * (1 - p) ^ (size g a - t a)| ≤ (n : ℝ) ^ (-(1 / 8) : ℝ)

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

/-- The profile average is determined by the environment. -/
theorem average_determined [Fintype G] {h d : ℕ} {p : ℝ} {f : ℕ → ℝ} {g : Fin n → Option G} {X₀ X : Table n}
    (hX : X ∈ environment g d X₀) (I : Finset (Fin n)) : average h p f g X₀ I = average h p f g X I := by
  rw [avg_eq, avg_eq]; exact _root_.BallsGroup.M_env (mem_filter.1 hX).2 I

/-- The profile average is the conditional mean of the score given the environment. -/
theorem average_mean [Fintype G] {h d : ℕ} {p : ℝ} {f : ℕ → ℝ} {g : Fin n → Option G} {X₀ : Table n} (h₀ : X₀ ∈ tables n d)
    {I : Finset (Fin n)} (hI : I ∈ indices g h) :
    (∑ X ∈ environment g d X₀, score h p f X I) / #(environment g d X₀) = average h p f g X₀ I := by
  have ne : (0 : ℝ) < #(environment g d X₀) := by
    exact_mod_cast card_pos.2 ⟨X₀, mem_filter.2 ⟨h₀, (⟨fun _ _ => rfl, fun _ _ => rfl⟩ : Same g X₀ X₀)⟩⟩
  rw [div_eq_iff ne.ne', mul_comm, avg_eq, env_eq]
  simp only [score_eq]
  exact _root_.BallsGroup.M_mean (mem_filter.1 hI).2.2

/-- The frequency test fails with probability at most exp(-n^(3/4 - eps)) for every eps and all
large n, uniformly in the degree, the groups and the rows set aside, on either side. -/
theorem frequency_test {η : ℝ} (hη : 0 < η) (h : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n →
    η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (g : Fin n → Option G), Grouped (width n) g → ∀ side : Bool,
      pr n d (fun X => ¬ Frequent h (d / n) g (view side X)) ≤ Real.exp (-(n : ℝ) ^ (3 / 4 - ε)) := by
  obtain ⟨n₀, H⟩ := _root_.BallsGroup.frequency_sides hη h hε
  refine ⟨n₀, fun n d hn d1 d2 G _ g hg side => (pr_le fun X hX hF => hX ?_).trans (H n d hn d1 d2 G g hg side)⟩
  intro F hF' t
  have := hF F hF' t
  convert this
  all_goals rfl

/-- For fixed eps the largest absolute profile average exceeds eps sqrt(n log n) with probability
tending to zero, uniformly in the same sense. -/
theorem small_averages {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (g : Fin n → Option G),
      Grouped (width n) g → ∀ side : Bool,
        pr n d (fun X => ε * Real.sqrt (n * Real.log n) < largest h (d / n) f g (view side X)) ≤ δ := by
  obtain ⟨n₀, H⟩ := _root_.BallsGroup.profile_sides hη (h := h) hf hε hδ
  refine ⟨n₀, fun n d hn d1 d2 G _ g hg side => (pr_le fun X h2 => ?_).trans (H n d hn d1 d2 G g hg side)⟩
  unfold largest at h2
  rcases isEmpty_or_nonempty (indices g h) with q | q
  · rw [Real.iSup_of_isEmpty] at h2
    exact absurd h2 (not_lt.2 (by positivity))
  · obtain ⟨I, hI⟩ := exists_lt_of_lt_ciSup h2
    rw [avg_eq] at hI
    exact ⟨I, I.2, hI⟩

end FiniteMath.Verification.BallsEnvironment
