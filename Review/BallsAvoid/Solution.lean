module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.BallsLowProof.OneSide
public import Review.BallsBothProof.LowerOne
public import Review.BallsBothProof.UpperBoth
public import Review.BallsBothProof.Local
public import Review.BallsPackProof.Extended

@[expose] public section

/-! # How rare is a small maximum?

Companion to Paper 8, Rank distance in regular binary matrices, the theorem on the probability that
all scores are low. A table has n rows, n columns and exactly d ones on every line, and is chosen
uniformly, with p = d/n between eta and 1 - eta. An index is a set of h rows or of h columns. Its
normalized score W sums over the n positions the residual g(number of ones on the index) of a fixed
function f that is not affine on 0, ..., h. The threshold is T(x) = sqrt(n) (u_0 + x/u_0) with
u_0 = sqrt((2h-1) log n), and Lambda is binom(n, h) times the normal tail at u_0 + x/u_0. With m
sides, m = 1 or 2, no score exceeds T(x) with probability exp(-(m + o(1)) Lambda). -/

noncomputable section
namespace FiniteMath.Verification.BallsAvoid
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

/-- The entry at line i and position j. An index is a pair of a side and a set of lines, and the
side `true` means rows, the side `false` columns. -/
def entry {n : ℕ} (X : Table n) (side : Bool) (i j : Fin n) : Bool := if side then X i j else X j i

/-- The number of ones at position j on the lines of the index I. -/
def ones {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I.2 | entry X I.1 i j = true}

/-- The normalized score W of the index I. -/
def score {n : ℕ} (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ j, residual h p f (ones X I j)

/-- f is not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

/-- The indices: sets of h lines on the given sides. For one side m = 1, for both sides m = 2. -/
def indices (sides : Finset Bool) (n h : ℕ) : Finset (Bool × Finset (Fin n)) := sides ×ˢ powersetCard h univ

/-- The tail of the standard normal law. -/
def tail (u : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi u)

/-- u_0 = sqrt((2h - 1) log n). -/
def base (h n : ℕ) : ℝ := Real.sqrt ((2 * h - 1) * Real.log n)

/-- u = u_0 + x/u_0. -/
def level (h n : ℕ) (x : ℝ) : ℝ := base h n + x / base h n

/-- The threshold T(x) = sqrt(n) u. -/
def threshold (h n : ℕ) (x : ℝ) : ℝ := Real.sqrt n * level h n x

/-- Lambda = binom(n, h) times the normal tail at u. -/
def rate (h n : ℕ) (x : ℝ) : ℝ := n.choose h * tail (level h n x)

variable {n d : ℕ}
lemma res_eq : @residual = @_root_.BallsNormal.res := by
  have b1 : @mean = @_root_.BallsNormal.bern := rfl
  have b2 : @slope = @_root_.BallsNormal.slope := by funext h p f; simp only [slope, _root_.BallsNormal.slope, b1]
  have b3 : @tau = @_root_.BallsNormal.tau := by funext h p f; simp only [tau, _root_.BallsNormal.tau, b1, b2]
  funext h p f t; simp only [residual, _root_.BallsNormal.res, b1, b2, b3]
lemma score_rows (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Finset (Fin n)) : score h p f X (true, I) = _root_.BallsGroup.W h p f X I := by
  unfold score _root_.BallsGroup.W; rw [res_eq]; rfl
lemma score_columns (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (X : Table n) (I : Finset (Fin n)) : score h p f X (false, I) = _root_.BallsGroup.W h p f (_root_.BallsRows.flip X) I := by
  unfold score _root_.BallsGroup.W; rw [res_eq]; rfl
lemma mem_index {sides : Finset Bool} {h : ℕ} {s : Bool} {I : Finset (Fin n)} : (s, I) ∈ indices sides n h ↔ s ∈ sides ∧ #I = h := by
  simp [indices, mem_powersetCard]
lemma pr_eq (E : Table n → Prop) : pr n d E = _root_.BallsNormal.prob n d E := rfl
lemma pr_mono {E F : Table n → Prop} (h : ∀ X, E X → F X) : pr n d E ≤ pr n d F := _root_.BallsRows.prob_mono fun X _ => h X
/-- The law is unchanged when rows and columns are exchanged. -/
lemma pr_flip (E : Table n → Prop) : pr n d (fun X => E (_root_.BallsRows.flip X)) = pr n d E := _root_.BallsRows.prob_flip E
lemma rate_nonneg (h n : ℕ) (x : ℝ) : 0 ≤ rate h n x := _root_.BallsRows.rate_nonneg h n x
lemma sides_cases {sides : Finset Bool} (hs : sides.Nonempty) : (∃ s, sides = {s}) ∨ sides = univ := by
  revert hs; revert sides; decide
/-- One side of the table, with J omitted. -/
lemma side_event {h : ℕ} {p : ℝ} {f : ℕ → ℝ} {t : ℝ} {J : Finset (Fin n)} (s : Bool) :
    pr n d (fun X => ∀ I ∈ indices {s} n h, (I.1 = s → Disjoint I.2 J) → score h p f X I ≤ t) =
      pr n d (fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → _root_.BallsGroup.W h p f X I ≤ t) := by
  cases s
  · rw [← pr_flip fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → _root_.BallsGroup.W h p f X I ≤ t]
    congr 1; funext X; apply propext
    constructor
    · intro H I hI hJ; rw [← score_columns]; exact H (false, I) (mem_index.2 ⟨by simp, hI⟩) fun _ => hJ
    · rintro H ⟨s, I⟩ hI hJ
      obtain ⟨h1, h2⟩ := mem_index.1 hI
      obtain rfl := mem_singleton.1 h1
      rw [score_columns]; exact H I h2 (hJ rfl)
  · congr 1; funext X; apply propext
    constructor
    · intro H I hI hJ; rw [← score_rows]; exact H (true, I) (mem_index.2 ⟨by simp, hI⟩) fun _ => hJ
    · rintro H ⟨s, I⟩ hI hJ
      obtain ⟨h1, h2⟩ := mem_index.1 hI
      obtain rfl := mem_singleton.1 h1
      rw [score_rows]; exact H I h2 (hJ rfl)
theorem low_side {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ A →
      ∀ (s : Bool) (J : Finset (Fin n)), #J ≤ h →
        pr n d (fun X => ∀ I ∈ indices {s} n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((1 - ε) * rate h n x)) := by
  obtain ⟨δ, d0, H⟩ := _root_.BallsPack.one_sided_ext _root_.BallsLow.one_bound hη hf A hε
  have small : ∀ᶠ n : ℕ in Filter.atTop, (h : ℝ) ≤ δ * √(n / Real.log n) := by
    filter_upwards [_root_.BallsTilt.ev_log ((h / δ) ^ 2) 1 (s := 1) one_pos, _root_.BallsGroup.log_top.eventually_ge_atTop 1] with n h1 h2
    rw [← div_le_iff₀' d0]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by linarith)]
    simpa using h1
  obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 (H.and small)
  refine ⟨n₀, fun n d hn d1 d2 x hx hx1 s J hJ => ?_⟩
  obtain ⟨H1, H2⟩ := H n hn
  rw [side_event]
  exact H1 d d1 d2 J (le_trans (by exact_mod_cast hJ) H2) x hx hx1
theorem raised {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) (A : ℝ) {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A → ∀ (s : Bool) (J : Finset (Fin n)), #J ≤ h →
      pr n d (fun X => ∀ I ∈ indices univ n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x + if I.1 = s then 0 else C) ≤
        Real.exp (-((2 - ε) * rate h n x)) := by
  obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 (_root_.BallsRows.upper_both _root_.BallsLow.one_bound hη hf A C hC hε)
  refine ⟨n₀, fun n d hn d1 d2 x hx s J hJ => ?_⟩
  refine le_trans ?_ (H n hn d d1 d2 x hx J hJ)
  cases s
  · rw [← pr_flip]
    refine pr_mono fun X hX => ⟨fun I hI hIJ => ?_, fun I hI => ?_⟩
    · have := hX (false, I) (mem_index.2 ⟨mem_univ _, hI⟩) fun _ => hIJ
      rw [score_columns] at this
      simp at this; exact this
    · have := hX (true, I) (mem_index.2 ⟨mem_univ _, hI⟩) (by simp)
      rw [score_rows] at this
      simp at this; exact this
  · refine pr_mono fun X hX => ⟨fun I hI hIJ => ?_, fun I hI => ?_⟩
    · have := hX (true, I) (mem_index.2 ⟨mem_univ _, hI⟩) fun _ => hIJ
      rw [score_rows] at this
      simp at this; exact this
    · have := hX (false, I) (mem_index.2 ⟨mem_univ _, hI⟩) (by simp)
      rw [score_columns] at this
      simp at this; exact this
theorem omitting {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {sides : Finset Bool} (hs : sides.Nonempty) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A → ∀ s ∈ sides, ∀ J : Finset (Fin n), #J ≤ h →
      pr n d (fun X => ∀ I ∈ indices sides n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((#sides - ε) * rate h n x)) := by
  rcases sides_cases hs with ⟨s, rfl⟩ | rfl
  · obtain ⟨n₁, H⟩ := low_side hη hf A hε
    obtain ⟨n₂, R⟩ := Filter.eventually_atTop.1 (_root_.BallsRows.x_range A)
    refine ⟨max n₁ n₂, fun n d hn d1 d2 x hx s' hs' J hJ => ?_⟩
    obtain rfl := mem_singleton.1 hs'
    rw [card_singleton, Nat.cast_one]
    exact H n d ((le_max_left _ _).trans hn) d1 d2 x (R n ((le_max_right _ _).trans hn) x hx) (abs_le.1 hx).2 s' J hJ
  · obtain ⟨n₀, H⟩ := raised hη hf A le_rfl hε
    refine ⟨n₀, fun n d hn d1 d2 x hx s _ J hJ => ?_⟩
    have := H n d hn d1 d2 x hx s J hJ
    simpa using this

/-- Lambda = (1 + o(1)) b_0 e^(-x) / (h! sqrt(2 pi)) with b_0 = sqrt(n)/u_0, uniformly for x in a
fixed compact interval. -/
theorem rate_asymptotic {h : ℕ} (h2 : 2 ≤ h) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : ℝ, |x| ≤ A →
    |rate h n x - Real.sqrt n / base h n * Real.exp (-x) / (h.factorial * Real.sqrt (2 * Real.pi))| ≤
      ε * (Real.sqrt n / base h n * Real.exp (-x) / (h.factorial * Real.sqrt (2 * Real.pi))) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨n₁, H⟩ := Filter.eventually_atTop.1 (_root_.BallsPack.rate_asymp hh A hε)
  obtain ⟨n₂, R⟩ := Filter.eventually_atTop.1 (_root_.BallsRows.x_range A)
  refine ⟨max n₁ n₂, fun n hn x hx => ?_⟩
  have r := R n ((le_max_right _ _).trans hn) x hx
  have c := (Int.ceil_lt_add_one (2 * Real.log (Real.log n))).le
  have := H n ((le_max_left _ _).trans hn) x (by linarith) (abs_le.1 hx).2
  have e : Real.sqrt n / base h n * Real.exp (-x) / (h.factorial * Real.sqrt (2 * Real.pi)) = _root_.BallsPack.c1 h * _root_.BallsPack.b0 h n * Real.exp (-x) := by
    change Real.sqrt n / base h n * Real.exp (-x) / (h.factorial * Real.sqrt (2 * Real.pi)) = 1 / (h.factorial * Real.sqrt (2 * Real.pi)) * (Real.sqrt n / base h n) * Real.exp (-x)
    ring
  rw [e]; exact this

/-- For any fixed f that is not affine, uniformly in the degree and for x in a fixed compact
interval, the probability that W_I <= T(x) for every index I is exp(-(m + o(1)) Lambda). The set of
sides may be the rows alone, the columns alone (m = 1), or both (m = 2). -/
theorem avoid {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {sides : Finset Bool} (hs : sides.Nonempty) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A →
      Real.exp (-((#sides + ε) * rate h n x)) ≤ pr n d (fun X => ∀ I ∈ indices sides n h, score h (d / n) f X I ≤ threshold h n x) ∧
      pr n d (fun X => ∀ I ∈ indices sides n h, score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((#sides - ε) * rate h n x)) := by
  obtain ⟨n₁, U⟩ := omitting hη hf hs A hε
  have L : ∃ n₂ : ℕ, ∀ n d : ℕ, n₂ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A →
      Real.exp (-((#sides + ε) * rate h n x)) ≤ pr n d (fun X => ∀ I ∈ indices sides n h, score h (d / n) f X I ≤ threshold h n x) := by
    rcases sides_cases hs with ⟨s, rfl⟩ | rfl
    · obtain ⟨n₂, H⟩ := Filter.eventually_atTop.1 (_root_.BallsRows.lower_one hη hf A hε)
      refine ⟨n₂, fun n d hn d1 d2 x hx => ?_⟩
      have e := side_event (n := n) (d := d) (h := h) (p := d / n) (f := f) (t := threshold h n x) (J := ∅) s
      simp only [disjoint_empty_right, implies_true, forall_const] at e
      rw [e, card_singleton, Nat.cast_one]
      exact H n hn d d1 d2 x hx
    · obtain ⟨n₂, H⟩ := Filter.eventually_atTop.1 (_root_.BallsRows.lower_both' hη hf A hε)
      refine ⟨n₂, fun n d hn d1 d2 x hx => ?_⟩
      have c : ((#(univ : Finset Bool) : ℕ) : ℝ) = 2 := by norm_num
      rw [c]
      refine (H n hn d d1 d2 x hx).trans (pr_mono fun X hX => ?_)
      rintro ⟨s, I⟩ hI
      have hc := (mem_index.1 hI).2
      cases s
      · rw [score_columns]; exact hX.2 I hc
      · rw [score_rows]; exact hX.1 I hc
  obtain ⟨n₂, L⟩ := L
  obtain ⟨s, hs'⟩ := hs
  refine ⟨max n₁ n₂, fun n d hn d1 d2 x hx => ⟨L n d ((le_max_right _ _).trans hn) d1 d2 x hx, ?_⟩⟩
  exact (pr_mono fun X hX I hI _ => hX I hI).trans (U n d ((le_max_left _ _).trans hn) d1 d2 x hx s hs' ∅ (by simp))

/-- The upper bound also holds on omitting every test that meets one set J of at most h lines on one
side s. -/
theorem avoid_omitting {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {sides : Finset Bool} (hs : sides.Nonempty) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A → ∀ s ∈ sides, ∀ J : Finset (Fin n), #J ≤ h →
      pr n d (fun X => ∀ I ∈ indices sides n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((#sides - ε) * rate h n x)) := omitting hη hf hs A hε

/-- For m = 2 one may in addition raise the threshold on the other side by a constant C. -/
theorem avoid_raised {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) (A : ℝ) {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, |x| ≤ A → ∀ (s : Bool) (J : Finset (Fin n)), #J ≤ h →
      pr n d (fun X => ∀ I ∈ indices univ n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x + if I.1 = s then 0 else C) ≤
        Real.exp (-((2 - ε) * rate h n x)) := raised hη hf A hC hε

/-- For m = 1, that is on one side s, the upper bound, including the omission, also holds for
-ceil(2 log log n) <= x <= 0. -/
theorem avoid_low {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ x : ℝ, -(⌈2 * Real.log (Real.log n)⌉ : ℝ) ≤ x → x ≤ 0 →
      ∀ (s : Bool) (J : Finset (Fin n)), #J ≤ h →
        pr n d (fun X => ∀ I ∈ indices {s} n h, (I.1 = s → Disjoint I.2 J) → score h (d / n) f X I ≤ threshold h n x) ≤ Real.exp (-((1 - ε) * rate h n x)) := by
  obtain ⟨n₀, H⟩ := low_side hη hf 0 hε
  exact ⟨n₀, fun n d hn d1 d2 x hx hx0 s J hJ => H n d hn d1 d2 x hx hx0 s J hJ⟩

end FiniteMath.Verification.BallsAvoid
