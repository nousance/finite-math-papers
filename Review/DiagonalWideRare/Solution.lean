module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Review.DiagonalWideRareProof.Terms

@[expose] public section

/-! # Varying row intersections in a wide rectangle: choosing the event

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 5.2, from "Choosing the event" to its end. The tables
have m rows, m even, density one half, and a width n that is a multiple of N = binom(m, m/2). H is uniform among the tables with n/2
ones in every row and m/2 ones in every column. For l = m or l = m^3 put u = m √l + l; the event F says that the statistic
8 (Y - Y₀) / (γ n) of display (chisq) lies in [u, 2u]. For each m the width n is chosen so large that n ≥ m^6 and that pr(F) is
within a factor two of its limit as n grows with m fixed. All constants c, C below are absolute, and m₀ says how large m has to be.
The Hanson-Wright inequality, a cited theorem, is an explicit hypothesis where display (signed) is used. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalWideRare
open Finset MeasureTheory Filter Topology
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The conditional expectation of X given E. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- M(F) = pr(F | Z) / pr(F). -/
def M {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- Y = tr (W W^t)^2. -/
def Y {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := ((W d H * (W d H).transpose) ^ 2).trace

/-- Y_0, with s = δ(1 - δ) and s_0 = 1 - 2s. -/
def Y₀ (m n d : ℕ) : ℝ :=
  let s := density n d * (1 - density n d)
  let s₀ := 1 - 2 * s
  ((m : ℝ) ^ 2 * n ^ 2 * s ^ 2 + m ^ 2 * n * s * (m * s - s₀)) / (m - 1)

/-- γ = m (m - 2) / ((m - 1) (m - 3)). -/
def γ (m : ℕ) : ℝ := m * (m - 2) / ((m - 1) * (m - 3))

/-- D₀ = m (m - 3) / 2. -/
def D₀ (m : ℕ) : ℝ := m * (m - 3) / 2

/-- u = m √l + l. -/
def u (m l : ℕ) : ℝ := m * √l + l

/-- The statistic on the left of display (chisq), at density one half. -/
def statistic (m n : ℕ) (H : Fin m → Fin n → Bool) : ℝ := 8 * (Y (n / 2) H - Y₀ m n (n / 2)) / (γ m * n)

/-- The event F: the statistic lies in [u, 2u]. -/
def F (m l n : ℕ) (H : Fin m → Fin n → Bool) : Prop := u m l ≤ statistic m n H ∧ statistic m n H ≤ 2 * u m l

/-- The probability of F. -/
def prF (m l n : ℕ) : ℝ := pr m n (n / 2) (m / 2) (F m l n)

/-- L = -log pr(F). -/
def L (m l n : ℕ) : ℝ := -Real.log (prF m l n)

/-- The mean of ψ(|g|^2) for a standard Gaussian vector g with k entries, that is, of ψ under the chi-square law with k degrees
of freedom. -/
def chiSquareMean (k : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  (√(2 * Real.pi) ^ k)⁻¹ * ∫ g : Fin k → ℝ, Real.exp (-(1 / 2 * ∑ i, g i ^ 2)) * ψ (∑ i, g i ^ 2)

/-- The limiting probability: a variable χ² with D₀ degrees of freedom has χ² - D₀ in [u, 2u]. -/
def limitPr (m l : ℕ) : ℝ :=
  chiSquareMean (m * (m - 3) / 2) fun t => if u m l ≤ t - D₀ m ∧ t - D₀ m ≤ 2 * u m l then 1 else 0

/-- The chi-square Chernoff exponent I(x) = (x - D₀ - D₀ log(x / D₀)) / 2. -/
def exponent (m : ℕ) (x : ℝ) : ℝ := (x - D₀ m - D₀ m * Real.log (x / D₀ m)) / 2

/-- The choice of n: a multiple of N = binom(m, m/2), at least m^6, for which pr(F) is within a factor two of its limiting value. -/
def Chosen (m l n : ℕ) : Prop :=
  m.choose (m / 2) ∣ n ∧ m ^ 6 ≤ n ∧ 1 / 2 * limitPr m l ≤ prF m l n ∧ prF m l n ≤ 2 * limitPr m l

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

theorem ite_iff {p q : Prop} {i : Decidable p} {j : Decidable q} (h : p ↔ q) :
    (@ite ℝ p i 1 0) = @ite ℝ q j 1 0 := by
  by_cases c : p
  · rw [if_pos c, if_pos (h.1 c)]
  · rw [if_neg c, if_neg fun r => c (h.2 r)]

theorem limitPr_eq (m l : ℕ) : limitPr m l = DiagonalRare.lp m l := by
  have e : (fun t : ℝ => if u m l ≤ t - D₀ m ∧ t - D₀ m ≤ 2 * u m l then (1 : ℝ) else 0) =
      fun t => DiagonalRare.ind (Set.Icc (DiagonalRare.uu m l) (2 * DiagonalRare.uu m l)) (t - m * (m - 3) / 2) := by
    funext t; unfold DiagonalRare.ind; exact ite_iff Iff.rfl
  exact congrArg (DiagonalWide.chi (m * (m - 3) / 2)) e

theorem chosen_iff {m l n : ℕ} : Chosen m l n ↔ DiagonalRare.Cho m l n := by
  unfold Chosen; rw [limitPr_eq]; exact Iff.rfl

theorem range {m l : ℕ} (hm : 200 ≤ m) (hl : l = m ∨ l = m ^ 3) : m ≤ l ∧ l ≤ m ^ 3 := by
  have : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  rcases hl with rfl | rfl <;> exact ⟨by omega, by omega⟩

/-- For fixed m and l the probability of F tends to its limiting value as n grows through the multiples of N. -/
theorem limit_value {m l : ℕ} (hm : Even m) (h4 : 4 ≤ m) (hl : l = m ∨ l = m ^ 3) :
    Tendsto (fun k : ℕ => prF m l (m.choose (m / 2) * k)) atTop (𝓝 (limitPr m l)) := by
  rw [limitPr_eq]; exact DiagonalRare.P_limit hm h4

/-- "Choose n sufficiently large": for each large m, every sufficiently large multiple n of N is a possible choice. -/
theorem choice : ∃ m₀ : ℕ, ∀ m l : ℕ, m₀ ≤ m → Even m → (l = m ∨ l = m ^ 3) →
    ∀ᶠ k : ℕ in atTop, Chosen m l (m.choose (m / 2) * k) := by
  refine ⟨200, fun m l hm he hl => ?_⟩
  filter_upwards [DiagonalRare.chosen he hm (range hm hl).1] with k hk
  exact chosen_iff.2 hk

/-- The Chernoff exponent at x = D₀ + u: I(x) = Θ(u^2 / (D₀ + u)) = Θ(l), and pr(χ² ≥ x) ≤ exp(-I(x)). -/
theorem chernoff : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m l : ℕ, 4 ≤ m → (l = m ∨ l = m ^ 3) →
    c * (u m l ^ 2 / (D₀ m + u m l)) ≤ exponent m (D₀ m + u m l) ∧ exponent m (D₀ m + u m l) ≤ C * (u m l ^ 2 / (D₀ m + u m l)) ∧
    c * l ≤ exponent m (D₀ m + u m l) ∧ exponent m (D₀ m + u m l) ≤ C * l ∧
    chiSquareMean (m * (m - 3) / 2) (fun t => if D₀ m + u m l ≤ t then 1 else 0) ≤ Real.exp (-exponent m (D₀ m + u m l)) := by
  refine ⟨1 / 8, 8, by norm_num, by norm_num, fun m l h4 hl => ?_⟩
  have h1 : m ≤ l := by
    rcases hl with rfl | rfl
    · exact le_rfl
    · exact Nat.le_self_pow (by norm_num) m
  have hl1 : 1 ≤ l := by omega
  obtain ⟨a, b, c⟩ := DiagonalRare.exponent h4 hl1
  obtain ⟨-, -, o⟩ := DiagonalRare.order h4 hl1
  have u0 := DiagonalRare.uu_pos (m := m) hl1
  have d0 : 0 < DiagonalRare.D0 m := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast h4
    exact lt_of_lt_of_le (by positivity) (DiagonalRare.D0_bounds h4).1
  have q : 0 ≤ DiagonalRare.uu m l ^ 2 / (DiagonalRare.D0 m + DiagonalRare.uu m l) := by positivity
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  refine ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num) q), le_trans (by linarith) c, b.trans (by linarith), ?_⟩
  have e : (fun t : ℝ => if D₀ m + u m l ≤ t then (1 : ℝ) else 0) = DiagonalRare.ind (Set.Ici (DiagonalRare.D0 m + DiagonalRare.uu m l)) := by
    funext t; unfold DiagonalRare.ind; exact ite_iff Iff.rfl
  exact (congrArg (DiagonalWide.chi (m * (m - 3) / 2)) e).trans_le (DiagonalRare.tail h4 hl1)

/-- The limiting probability is exp(-Θ(l)). -/
theorem limiting_probability : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m l : ℕ, m₀ ≤ m → Even m → (l = m ∨ l = m ^ 3) →
    Real.exp (-(C * l)) ≤ limitPr m l ∧ limitPr m l ≤ Real.exp (-(c * l)) := by
  refine ⟨1 / 4, 25, by norm_num, by norm_num, 200, fun m l hm he hl => ?_⟩
  have h1 := (range hm hl).1
  rw [limitPr_eq]
  refine ⟨DiagonalRare.lp_lower hm h1, (DiagonalRare.lp_upper (by omega) (by omega)).trans (le_of_eq ?_)⟩
  congr 1; ring

/-- Hence L = Θ(l). -/
theorem rarity : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m l n : ℕ, m₀ ≤ m → Even m → (l = m ∨ l = m ^ 3) → Chosen m l n →
    0 < prF m l n ∧ c * l ≤ L m l n ∧ L m l n ≤ C * l := by
  exact ⟨1 / 8, 26, by norm_num, by norm_num, 200, fun m l n hm he hl hn => DiagonalRare.rarity hm (range hm hl).1 (chosen_iff.1 hn)⟩

/-- The last display: M(F) - 1 = (4 / n^4) E[Y - Y₀ | F] + O(m/n^3 + L^3/n^6) = Θ(u / n^3), wherever the diagonal is placed. -/
theorem change (hw : HansonWrightStatement) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m l n : ℕ, m₀ ≤ m → Even m →
    (l = m ∨ l = m ^ 3) → Chosen m l n → ∀ π : Fin m ↪ Fin n,
      |M (n / 2) (m / 2) π (F m l n) - 1 -
        4 / n ^ 4 * mean m n (n / 2) (m / 2) (F m l n) fun H => Y (n / 2) H - Y₀ m n (n / 2)| ≤
          C * (m / n ^ 3 + L m l n ^ 3 / n ^ 6) ∧
      c * (u m l / n ^ 3) ≤ M (n / 2) (m / 2) π (F m l n) - 1 ∧ M (n / 2) (m / 2) π (F m l n) - 1 ≤ C * (u m l / n ^ 3) := by
  obtain ⟨m₀, h2, C, C0, h⟩ := DiagonalRare.change hw
  refine ⟨1 / 4, C + 4, by norm_num, by linarith, m₀, fun m l n hm he hl hn π => ?_⟩
  obtain ⟨r1, r2⟩ := range (h2.trans hm) hl
  have ch := chosen_iff.1 hn
  obtain ⟨p0, L1, -⟩ := DiagonalRare.rarity (h2.trans hm) r1 ch
  obtain ⟨a, b, c⟩ := h m l n hm he r1 r2 ch π
  have L0 : 0 ≤ L m l n := le_trans (by positivity) L1
  have u0 : 0 ≤ u m l := by unfold u; positivity
  refine ⟨a.trans ?_, b, c.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (by positivity) (div_nonneg (pow_nonneg L0 3) (by positivity)))
  · exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg u0 (by positivity))

/-- At l = m the first term m √(1+L) / n^3 of display (transfer) dominates the other two, L/n^3 and L^2/n^4, and M(F) - 1 is
positive and of its order. -/
theorem first_dominates (hw : HansonWrightStatement) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ,
    ∀ m n : ℕ, m₀ ≤ m → Even m → Chosen m m n →
      L m m n / n ^ 3 + L m m n ^ 2 / n ^ 4 ≤ ε * (m * √(1 + L m m n) / n ^ 3) ∧ ∀ π : Fin m ↪ Fin n,
      c * (m * √(1 + L m m n) / n ^ 3) ≤ M (n / 2) (m / 2) π (F m m n) - 1 ∧
      M (n / 2) (m / 2) π (F m m n) - 1 ≤ C * (m * √(1 + L m m n) / n ^ 3) := by
  obtain ⟨m₁, h2, C, C0, h⟩ := DiagonalRare.change hw
  refine ⟨1 / 24, 24, by norm_num, by norm_num, fun ε hε => ?_⟩
  obtain ⟨m₂, h3⟩ := DiagonalRare.first hε
  refine ⟨m₁ + m₂, fun m n hm he hn => ?_⟩
  have m2 : 200 ≤ m := by omega
  have ch := chosen_iff.1 hn
  obtain ⟨p0, L1, L2⟩ := DiagonalRare.rarity m2 le_rfl ch
  have mn : m ^ 6 ≤ n := ch.2.1
  obtain ⟨a, b, c⟩ := h3 m n _ (by omega) m2 mn L1 L2
  refine ⟨a, fun π => ?_⟩
  obtain ⟨-, d, e⟩ := h m m n (by omega) he le_rfl (Nat.le_self_pow (by norm_num) m) ch π
  exact ⟨b.trans d, e.trans c⟩

/-- At l = m^3 the second term L / n^3 of display (transfer) dominates the other two, m √(1+L) / n^3 and L^2/n^4, and M(F) - 1 is
positive and of its order. -/
theorem second_dominates (hw : HansonWrightStatement) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ,
    ∀ m n : ℕ, m₀ ≤ m → Even m → Chosen m (m ^ 3) n →
      m * √(1 + L m (m ^ 3) n) / n ^ 3 + L m (m ^ 3) n ^ 2 / n ^ 4 ≤ ε * (L m (m ^ 3) n / n ^ 3) ∧ ∀ π : Fin m ↪ Fin n,
      c * (L m (m ^ 3) n / n ^ 3) ≤ M (n / 2) (m / 2) π (F m (m ^ 3) n) - 1 ∧
      M (n / 2) (m / 2) π (F m (m ^ 3) n) - 1 ≤ C * (L m (m ^ 3) n / n ^ 3) := by
  obtain ⟨m₁, h2, C, C0, h⟩ := DiagonalRare.change hw
  refine ⟨1 / 104, 64, by norm_num, by norm_num, fun ε hε => ?_⟩
  obtain ⟨m₂, h3⟩ := DiagonalRare.second hε
  refine ⟨m₁ + m₂, fun m n hm he hn => ?_⟩
  have m2 : 200 ≤ m := by omega
  have ch := chosen_iff.1 hn
  have ml : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  obtain ⟨p0, L1, L2⟩ := DiagonalRare.rarity m2 ml ch
  have mn : m ^ 6 ≤ n := ch.2.1
  obtain ⟨a, b, c⟩ := h3 m n _ (by omega) m2 mn L1 L2
  refine ⟨a, fun π => ?_⟩
  obtain ⟨-, d, e⟩ := h m (m ^ 3) n (by omega) he ml le_rfl ch π
  exact ⟨b.trans d, e.trans c⟩

end FiniteMath.Verification.DiagonalWideRare
