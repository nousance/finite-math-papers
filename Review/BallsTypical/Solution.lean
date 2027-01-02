module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BallsTypicalProof.Core

@[expose] public section

/-! # The size of a typical rank ball

Companion to Paper 8, Rank distance in regular binary matrices, the corollary on the mass of one
filling family. A table has n rows, n columns and exactly d ones on every line, and is chosen
uniformly, with p = d/n between eta and 1 - eta. The ball of radius r around X consists of the
tables whose difference from X has real rank at most r. An index is a set of h = r + 1 rows or of
h columns. Its fiber consists of the tables that agree with X off these lines, and its score is the
sum over the n positions of log binom(h, number of ones on the index). The first theorem is the
sharp size of one fiber that the corollary rests on. -/

noncomputable section
namespace FiniteMath.Verification.BallsTypical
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

/-- The entry at line i and position j. An index is a pair of a side and a set of lines, and the
side `true` means rows, the side `false` columns. -/
def entry {n : ℕ} (X : Table n) (side : Bool) (i j : Fin n) : Bool := if side then X i j else X j i

/-- The number of ones at position j on the lines of the index I. -/
def ones {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I.2 | entry X I.1 i j = true}

/-- The indices: all sets of h rows and all sets of h columns. -/
def indices (n h : ℕ) : Finset (Bool × Finset (Fin n)) := univ ×ˢ powersetCard h univ

/-- The size F of the fiber at the index I: the tables that agree with X off the lines of I. -/
def fiber {n : ℕ} (d : ℕ) (X : Table n) (I : Bool × Finset (Fin n)) : ℕ :=
  #{Y ∈ tables n d | ∀ i, i ∉ I.2 → ∀ j, entry Y I.1 i j = entry X I.1 i j}

/-- The function f(t) = log binom(h, t). -/
def f (h t : ℕ) : ℝ := Real.log (h.choose t)

/-- The score S of the index I. -/
def score (h : ℕ) {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) : ℝ := ∑ j, f h (ones X I j)

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The number of tables in the ball of radius r around X, including X. -/
def ball {n : ℕ} (r d : ℕ) (X : Table n) : ℕ := #{Y ∈ tables n d | (difference Y X).rank ≤ r}

/-- The size of the largest fiber. -/
def largestFiber {n : ℕ} (r d : ℕ) (X : Table n) : ℕ := (indices n (r + 1)).sup (fiber d X)

/-- The centering b = sqrt(2 log N) - (log log N + log(4 pi)) / (2 sqrt(2 log N)). -/
def center (N : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log N) - (Real.log (Real.log N) + Real.log (4 * Real.pi)) / (2 * Real.sqrt (2 * Real.log N))

/-- The scale a_n = tau sqrt(n) / b, for N = 2 binom(n, r + 1) indices. -/
def spread (r n d : ℕ) : ℝ := tau (r + 1) (d / n) (f (r + 1)) * Real.sqrt n / center (2 * n.choose (r + 1))

/-- The factor C_n = sqrt(r + 1) / (2 pi n p (1 - p))^(r/2). -/
def factor (r n d : ℕ) : ℝ :=
  Real.sqrt (r + 1) / (2 * Real.pi * n * ((d : ℝ) / n * (1 - d / n))) ^ ((r : ℝ) / 2)

/-- The number V = sum of t_j (h - t_j) / (h (h - 1)) with h = r + 1, for the numbers t_j of ones on
the index. -/
def V (r : ℕ) {n : ℕ} (X : Table n) (I : Bool × Finset (Fin n)) : ℝ :=
  ∑ j, (ones X I j : ℝ) * ((r + 1 : ℕ) - ones X I j) / ((r + 1 : ℕ) * ((r + 1 : ℕ) - 1))

/-- The sharp size of a fiber, F = e^S sqrt(h) / (2 pi V)^(r/2) (1 + O(1/n)), whenever at least a
fixed positive fraction rho of the numbers t_j equal one. -/
theorem sharp_fiber {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, ∀ (n d : ℕ) (X : Table n) (I : Bool × Finset (Fin n)), 0 < n → Regular X d → #I.2 = r + 1 →
      ρ * n ≤ #{j | ones X I j = 1} →
        |fiber d X I / (Real.exp (score (r + 1) X I) * (Real.sqrt (r + 1) / (2 * Real.pi * V r X I) ^ ((r : ℝ) / 2))) - 1| ≤ K / n := by
  obtain ⟨K, K0, H⟩ := _root_.BallsTypical.sharp_fiber (h := r + 1) (by omega) hρ
  refine ⟨K, fun n d X I hn hX hI ho => ?_⟩
  have L := H n d X I hn hX hI (by
    refine ho.trans (le_of_eq ?_)
    unfold _root_.BallsTypical.total _root_.BallsTypical.one; rw [card_filter]; push_cast; rfl)
  have e : (fiber d X I : ℝ) = _root_.BallsTypical.fiber d X I := by
    obtain ⟨s, A⟩ := I
    cases s
    · exact congrArg Nat.cast (congrArg card (filter_congr fun Y _ => ⟨fun q j hj i => q j hj i, fun q j hj i => q j hj i⟩))
    · rfl
  have v0 : 0 ≤ 2 * Real.pi * V r X I := by
    refine mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
    have : (ones X I j : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast hI ▸ card_filter_le _ _
    apply div_nonneg <;> apply mul_nonneg <;> first | exact Nat.cast_nonneg _ | (push_cast at *; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have p : (2 * Real.pi * V r X I) ^ ((r : ℝ) / 2) = Real.sqrt (2 * Real.pi * V r X I) ^ (r + 1 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul v0, Nat.add_sub_cancel]; congr 1; ring
  rw [e, p]
  refine le_trans (le_of_eq ?_) L
  congr 2
  change _ = _ / Real.exp (score (r + 1) X I) * (Real.sqrt (2 * Real.pi * V r X I) ^ (r + 1 - 1) / _)
  rw [Nat.cast_add_one, div_mul_eq_div_div, div_div_eq_mul_div, mul_div_assoc]

/-- With probability tending to one, the same unique index K maximizes score and size, and the ball
has size (1 + o(1)) C_n e^S for the largest score S = S_K. -/
theorem winner {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      1 - ε < pr n d (fun X => ∃ K ∈ indices n (r + 1),
        (∀ I ∈ indices n (r + 1), I ≠ K → score (r + 1) X I < score (r + 1) X K ∧ fiber d X I < fiber d X K) ∧
          |ball r d X / (factor r n d * Real.exp (score (r + 1) X K)) - 1| ≤ ε) := by
  have fiber_eq : ∀ {n : ℕ} (d : ℕ) (X : Table n) (I : Bool × Finset (Fin n)), fiber d X I = _root_.BallsTypical.fiber d X I := by
    rintro n d X ⟨s, A⟩
    cases s
    · exact congrArg card (filter_congr fun Y _ => ⟨fun q j hj i => q j hj i, fun q j hj i => q j hj i⟩)
    · rfl
  have factor_eq : ∀ {n d : ℕ}, 0 < (d : ℝ) / n → (d : ℝ) / n < 1 → factor r n d = _root_.BallsTypical.factorC (r + 1) (n, d) := by
    intro n d q0 q1
    have s0 : 0 ≤ 2 * Real.pi * (n * ((d : ℝ) / n * (1 - d / n))) := by
      have := sub_pos.2 q1
      positivity
    unfold factor _root_.BallsTypical.factorC
    rw [mul_assoc (2 * Real.pi), show ((r + 1 : ℕ) : ℝ) = r + 1 by push_cast; rfl, Nat.add_sub_cancel]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul s0]; congr 1; ring
  have H := Metric.tendsto_nhds.1 (_root_.BallsTypical.core hη hr (show 0 < min (ε / 2) (1 / 4) by positivity) (min_le_right _ _)) ε hε
  obtain ⟨n₀, H⟩ := _root_.BallsGumbel.reg_iff.1 (H.and (_root_.BallsTypical.facts hη))
  refine ⟨n₀, fun n d hn a b => ?_⟩
  have dn : d ≤ n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact_mod_cast (show (d : ℝ) ≤ n by nlinarith)
  obtain ⟨u, _, _, _, _, _, q0, q1, ne⟩ := H n d hn a b (_root_.BallsGumbel.tables_nonempty dn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (_root_.BallsGumbel.prb_nonneg _ _), _root_.BallsTypical.prb_compl ne] at u
  refine lt_of_lt_of_le (sub_lt_comm.1 u) (_root_.BallsGumbel.prb_mono fun X _ hX => ?_)
  obtain ⟨K, k1, k2, _⟩ := hX
  refine ⟨K.1, K.2, fun I hI hIK => ?_, ?_⟩
  · have := k1 ⟨I, hI⟩ fun q => hIK (congrArg Subtype.val q)
    rw [fiber_eq, fiber_eq]
    exact ⟨this.1, by exact_mod_cast this.2⟩
  · rw [factor_eq q0 q1]
    refine le_trans k2 ?_
    linarith [min_le_left (ε / 2) (1 / 4)]

/-- The share of the largest fiber F: the variable (1/a_n) log(F / (ball - F)) converges in law to a
standard exponential variable. When the ball is the largest fiber the variable is infinite. -/
theorem share {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : 0 ≤ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      |pr n d (fun X => ball r d X = largestFiber r d X ∨
        y < Real.log (largestFiber r d X / (ball r d X - largestFiber r d X)) / spread r n d) - Real.exp (-y)| < ε := by
  have b1 : @mean = @_root_.BallsNormal.bern := rfl
  have b2 : @slope = @_root_.BallsNormal.slope := by funext h p f; simp only [slope, _root_.BallsNormal.slope, b1]
  have b3 : @tau = @_root_.BallsNormal.tau := by funext h p f; simp only [tau, _root_.BallsNormal.tau, b1, b2]
  have fiber_eq : ∀ {n : ℕ} (d : ℕ) (X : Table n) (I : Bool × Finset (Fin n)), fiber d X I = _root_.BallsTypical.fiber d X I := by
    rintro n d X ⟨s, A⟩
    cases s
    · exact congrArg card (filter_congr fun Y _ => ⟨fun q j hj i => q j hj i, fun q j hj i => q j hj i⟩)
    · rfl
  have H := Metric.tendsto_nhds.1 (_root_.BallsTypical.share_limit hη hr (fun a X => (largestFiber r a.2 X : ℝ)) (fun a X K hK => ?_) hy) ε hε
  · obtain ⟨n₀, H⟩ := _root_.BallsGumbel.reg_iff.1 H
    refine ⟨n₀, fun n d hn a b => ?_⟩
    have dn : d ≤ n := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      exact_mod_cast (show (d : ℝ) ≤ n by nlinarith)
    have u := H n d hn a b (_root_.BallsGumbel.tables_nonempty dn)
    rw [Real.dist_eq] at u
    have e : spread r n d = _root_.BallsTypical.an (r + 1) (n, d) := by
      unfold spread _root_.BallsTypical.an _root_.BallsGumbel.number
      rw [b3]; push_cast; rfl
    refine lt_of_eq_of_lt ?_ u
    congr 2
    refine congrArg (pr n d) (funext fun X => ?_)
    rw [e]
    refine congrArg₂ Or (propext ?_) rfl
    rw [sub_eq_zero]; exact Nat.cast_inj.symm
  · have k : largestFiber r a.2 X = _root_.BallsTypical.fiber a.2 X K.1 := by
      refine le_antisymm (Finset.sup_le fun I hI => ?_) ?_
      · rw [fiber_eq]
        by_cases q : I = K.1
        · rw [q]
        · exact_mod_cast (hK ⟨I, hI⟩ fun s => q (congrArg Subtype.val s)).le
      · rw [← fiber_eq]; exact Finset.le_sup (f := fiber a.2 X) K.2
    exact congrArg Nat.cast k

/-- The logarithm of the size of the ball, centered at n mu + tau sqrt(n) b + log C_n and divided by
a_n, converges in law to the Gumbel law. -/
theorem size {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      |pr n d (fun X => (Real.log (ball r d X) - (n * mean (r + 1) (d / n) (f (r + 1)) +
          tau (r + 1) (d / n) (f (r + 1)) * Real.sqrt n * center (2 * n.choose (r + 1)) + Real.log (factor r n d))) /
        spread r n d ≤ x) - Real.exp (-Real.exp (-x))| < ε := by
  have b1 : @mean = @_root_.BallsNormal.bern := rfl
  have b2 : @slope = @_root_.BallsNormal.slope := by funext h p f; simp only [slope, _root_.BallsNormal.slope, b1]
  have b3 : @tau = @_root_.BallsNormal.tau := by funext h p f; simp only [tau, _root_.BallsNormal.tau, b1, b2]
  have factor_eq : ∀ {n d : ℕ}, 0 < (d : ℝ) / n → (d : ℝ) / n < 1 → factor r n d = _root_.BallsTypical.factorC (r + 1) (n, d) := by
    intro n d q0 q1
    have s0 : 0 ≤ 2 * Real.pi * (n * ((d : ℝ) / n * (1 - d / n))) := by
      have := sub_pos.2 q1
      positivity
    unfold factor _root_.BallsTypical.factorC
    rw [mul_assoc (2 * Real.pi), show ((r + 1 : ℕ) : ℝ) = r + 1 by push_cast; rfl, Nat.add_sub_cancel]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul s0]; congr 1; ring
  have H := Metric.tendsto_nhds.1 (_root_.BallsTypical.size_limit hη hr x) ε hε
  obtain ⟨n₀, H⟩ := _root_.BallsGumbel.reg_iff.1 (H.and (_root_.BallsTypical.facts hη))
  refine ⟨n₀, fun n d hn a b => ?_⟩
  have dn : d ≤ n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact_mod_cast (show (d : ℝ) ≤ n by nlinarith)
  obtain ⟨u, _, _, _, _, _, q0, q1, ne⟩ := H n d hn a b (_root_.BallsGumbel.tables_nonempty dn)
  rw [Real.dist_eq] at u
  have e : spread r n d = _root_.BallsTypical.an (r + 1) (n, d) := by
    unfold spread _root_.BallsTypical.an _root_.BallsGumbel.number
    rw [b3]; push_cast; rfl
  have m : n * mean (r + 1) (d / n) (f (r + 1)) + tau (r + 1) (d / n) (f (r + 1)) * Real.sqrt n * center (2 * n.choose (r + 1)) =
      _root_.BallsTypical.mid (r + 1) (n, d) := by
    unfold _root_.BallsTypical.mid _root_.BallsGumbel.number
    rw [b3]; push_cast; rfl
  refine lt_of_eq_of_lt ?_ u
  rw [e, m, factor_eq q0 q1]; rfl

end FiniteMath.Verification.BallsTypical
