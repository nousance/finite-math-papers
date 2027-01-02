module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BallsPackProof.Final

@[expose] public section

/-! # Keeping a separated family

Companion to Paper 8, Rank distance in regular binary matrices, the theorem on the largest families
that survive erasures and on the largest families separated in rank. A table has n rows, n columns
and exactly d ones on every line, with p = d/n between eta and 1 - eta. Put h = r + 1 with r >= 1.
For m = 1, beta_1 is the largest fraction of the tables one can keep so that every kept table can be
identified after the erasure of any h rows at known positions. For m = 2 this must hold for any h
rows and also for any h columns. For alpha_r every two distinct kept tables must have a difference
of real rank greater than r. With u_0 = sqrt((2h-1) log n), b_0 = sqrt(n)/u_0 and
c_m = m/(h! sqrt(2 pi)),

-log beta_m = n mu + tau sqrt(n) u_0 + tau b_0 (1 + log(c_m/tau)) + o(b_0),

and the same holds for alpha_r with m = 2. -/

noncomputable section
namespace FiniteMath.Verification.BallsPacking
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

/-- The mean of F(B) for B binomial with parameters h and p. -/
def mean (h : ℕ) (p : ℝ) (F : ℕ → ℝ) : ℝ := ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * F t

/-- The slope beta = Cov(f(B), B) / (h p (1 - p)). -/
def slope (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  mean h p (fun t => (f t - mean h p f) * (t - h * p)) / (h * (p * (1 - p)))

/-- The distance tau of f from the affine functions, see `tau_least` in the folder BallsNormal. -/
def tau (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (mean h p fun t => (f t - mean h p f - slope h p f * (t - h * p)) ^ 2)

/-- The function f(t) = log binom(h, t). -/
def f (h t : ℕ) : ℝ := Real.log (h.choose t)

/-- Members of K that agree outside the rows I are equal, for every set I of h rows. So a kept table
is determined by what is left after the erasure of the rows I. -/
def RowsRestorable {n : ℕ} (h : ℕ) (K : Finset (Table n)) : Prop :=
  ∀ I : Finset (Fin n), #I = h → ∀ X ∈ K, ∀ Y ∈ K, (∀ i, i ∉ I → ∀ j, X i j = Y i j) → X = Y

/-- The same for every set I of h columns. -/
def ColumnsRestorable {n : ℕ} (h : ℕ) (K : Finset (Table n)) : Prop :=
  ∀ I : Finset (Fin n), #I = h → ∀ X ∈ K, ∀ Y ∈ K, (∀ j, j ∉ I → ∀ i, X i j = Y i j) → X = Y

/-- For m = 1 any h rows may be erased, for m = 2 any h rows or any h columns. -/
def Restorable (m : ℕ) {n : ℕ} (h : ℕ) (K : Finset (Table n)) : Prop :=
  RowsRestorable h K ∧ (m = 2 → ColumnsRestorable h K)

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- Every two distinct members of K have difference rank greater than r. -/
def Separated {n : ℕ} (r : ℕ) (K : Finset (Table n)) : Prop :=
  ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → r < (difference Y X).rank

/-- The largest fraction of the tables in a set K with the property P. -/
def largest (n d : ℕ) (P : Finset (Table n) → Prop) : ℝ :=
  ((((tables n d).powerset.filter P).sup card : ℕ) : ℝ) / #(tables n d)

/-- The fraction beta_m. -/
def beta (m h n d : ℕ) : ℝ := largest n d (Restorable m h)

/-- The fraction alpha_r. -/
def alpha (r n d : ℕ) : ℝ := largest n d (Separated r)

/-- u_0 = sqrt((2h - 1) log n). -/
def u₀ (h n : ℕ) : ℝ := Real.sqrt ((2 * h - 1) * Real.log n)

/-- b_0 = sqrt(n) / u_0. -/
def b₀ (h n : ℕ) : ℝ := Real.sqrt n / u₀ h n

/-- c_m = m / (h! sqrt(2 pi)). -/
def c (m h : ℕ) : ℝ := m / (h.factorial * Real.sqrt (2 * Real.pi))

/-- The terms n mu + tau sqrt(n) u_0 + tau b_0 (1 + log(c_m / tau)). -/
def cost (m h n d : ℕ) : ℝ :=
  n * mean h (d / n) (f h) + tau h (d / n) (f h) * Real.sqrt n * u₀ h n +
    tau h (d / n) (f h) * b₀ h n * (1 + Real.log (c m h / tau h (d / n) (f h)))

lemma cost_eq (m h n d : ℕ) : cost m h n d = _root_.BallsPack.price m h n (d / n) := by
  have e : c m h = m * _root_.BallsPack.c1 h := by unfold c _root_.BallsPack.c1; ring
  unfold cost _root_.BallsPack.price
  rw [e, mul_assoc (tau h (d / n) (f h)) (Real.sqrt n)]
  rfl

lemma beta_eq (m h n d : ℕ) : beta m h n d = _root_.BallsPack.largest n d (_root_.BallsPack.Allowed m h) := rfl
lemma alpha_eq (r n d : ℕ) : alpha r n d = _root_.BallsPack.largest n d (_root_.BallsPack.Separated r) := rfl

/-- The order alpha_r <= beta_2 <= beta_1, for all orders and degrees. -/
theorem order (n d r : ℕ) : alpha r n d ≤ beta 2 (r + 1) n d ∧ beta 2 (r + 1) n d ≤ beta 1 (r + 1) n d := by
  rw [alpha_eq, beta_eq, beta_eq]; exact _root_.BallsPack.order n d r

/-- The formula for beta_m, m = 1 and m = 2, uniformly in the degree. The fraction is positive, so the
logarithm has its usual meaning. -/
theorem pack {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {m : ℕ} (hm : m = 1 ∨ m = 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      0 < beta m (r + 1) n d ∧ |-Real.log (beta m (r + 1) n d) - cost m (r + 1) n d| ≤ ε * b₀ (r + 1) n := by
  obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 (_root_.BallsPack.pack hη hr hε)
  refine ⟨n₀, fun n d hn d1 d2 => ?_⟩
  obtain ⟨p, a, b, -⟩ := H n hn d d1 d2
  obtain ⟨o1, o2⟩ := _root_.BallsPack.order n d r
  rw [cost_eq, beta_eq]
  obtain rfl | rfl := hm
  · exact ⟨p.trans_le (o1.trans o2), a⟩
  · exact ⟨p.trans_le o1, b⟩

/-- The same formula holds for alpha_r with m = 2. -/
theorem pack_rank {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      0 < alpha r n d ∧ |-Real.log (alpha r n d) - cost 2 (r + 1) n d| ≤ ε * b₀ (r + 1) n := by
  obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 (_root_.BallsPack.pack hη hr hε)
  refine ⟨n₀, fun n d hn d1 d2 => ?_⟩
  obtain ⟨p, -, -, a⟩ := H n hn d d1 d2
  rw [cost_eq, alpha_eq]
  exact ⟨p, a⟩

/-- The cost of allowing the second orientation, log(beta_1 / beta_2) = tau b_0 log 2 + o(b_0). -/
theorem second_side {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      |Real.log (beta 1 (r + 1) n d / beta 2 (r + 1) n d) - tau (r + 1) (d / n) (f (r + 1)) * b₀ (r + 1) n * Real.log 2| ≤ ε * b₀ (r + 1) n := by
  obtain ⟨n₀, H⟩ := pack hη hr (Or.inl rfl) (half_pos hε)
  obtain ⟨n₁, H'⟩ := pack hη hr (Or.inr rfl) (half_pos hε)
  refine ⟨max (max n₀ n₁) 1, fun n d hn d1 d2 => ?_⟩
  have h1 := (le_max_left _ _).trans hn
  have n1 : 0 < n := (le_max_right _ _).trans hn
  obtain ⟨p1, a1⟩ := H n d ((le_max_left _ _).trans h1) d1 d2
  obtain ⟨p2, a2⟩ := H' n d ((le_max_right _ _).trans h1) d1 d2
  obtain ⟨q1, q2⟩ := _root_.BallsPack.p_range n1 d1 d2
  have t0 : 0 < tau (r + 1) (d / n) (f (r + 1)) := _root_.BallsNormal.tau_pos (hη.trans_le q1) (by linarith) (_root_.BallsTypical.nonaffine_log (by omega))
  have e : cost 2 (r + 1) n d - cost 1 (r + 1) n d = tau (r + 1) (d / n) (f (r + 1)) * b₀ (r + 1) n * Real.log 2 := by
    have c0 : 0 < c 1 (r + 1) := by unfold c; positivity
    have : c 2 (r + 1) / tau (r + 1) (d / n) (f (r + 1)) = 2 * (c 1 (r + 1) / tau (r + 1) (d / n) (f (r + 1))) := by unfold c; push_cast; ring
    unfold cost
    rw [this, Real.log_mul (by norm_num) (by positivity)]; ring
  rw [Real.log_div p1.ne' p2.ne', ← e]
  have := abs_le.1 a1
  have := abs_le.1 a2
  rw [abs_le]; constructor <;> linarith

/-- Requiring separation for every change of rank at most r costs only o(b_0) more. -/
theorem rank_cost {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n →
      |Real.log (beta 2 (r + 1) n d / alpha r n d)| ≤ ε * b₀ (r + 1) n := by
  obtain ⟨n₀, H⟩ := pack hη hr (Or.inr rfl) (half_pos hε)
  obtain ⟨n₁, H'⟩ := pack_rank hη hr (half_pos hε)
  refine ⟨max n₀ n₁, fun n d hn d1 d2 => ?_⟩
  obtain ⟨p1, a1⟩ := H n d ((le_max_left _ _).trans hn) d1 d2
  obtain ⟨p2, a2⟩ := H' n d ((le_max_right _ _).trans hn) d1 d2
  rw [Real.log_div p1.ne' p2.ne']
  have := abs_le.1 a1
  have := abs_le.1 a2
  rw [abs_le]; constructor <;> linarith

end FiniteMath.Verification.BallsPacking
