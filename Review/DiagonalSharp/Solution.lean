module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Field.ZMod
public import Review.DiagonalSharpProof.Sharp

@[expose] public section

/-! # The largest possible decrease is attained

Companion to Paper 8 (Forbidding loops in a dense regular digraph), the example after Corollary 4.3 (sharpness of the decrease).
The rows are the nonzero binary vectors x of length l ≥ 2, so m = 2^l - 1. The columns are labelled by the nonzero vectors y, each
used q times, so n = q m. The table has a one where the dot product of x and y is one modulo two. F is the set of all column
permutations of this table. All intersections of two rows are equal, Δ = 0, and M(F) = 1 - v^2/(4n) + O(m/n^3) with an absolute
constant. The Hanson-Wright inequality, a cited theorem, is an explicit hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalSharp
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- a = (1 - δ) / δ. -/
def a (n d : ℕ) : ℝ := (1 - density n d) / density n d

/-- v = a m / n. -/
def v (m n d : ℕ) : ℝ := a n d * m / n

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- M(F) = pr(F | Z) / pr(F). -/
def M {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- T = (H - δJ) / (δn). -/
def T {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  (density n d * n)⁻¹ • Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- τ_{2j} = tr (T T^t)^j. -/
def tau {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (j : ℕ) : ℝ := ((T d H * (T d H)ᵀ) ^ j).trace

/-- Δ = τ_4 - v^2 / (m - 1). -/
def Δ {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := tau d H 2 - v m n d ^ 2 / (m - 1)

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- The nonzero binary vectors of length l. -/
abbrev Nonzero (l : ℕ) := {x : Fin l → ZMod 2 // x ≠ 0}

/-- The numbering x of the rows by the nonzero vectors, each used once, and the labels y of the columns, each vector used q
times. -/
def Labels {l m n : ℕ} (q : ℕ) (x : Fin m → Nonzero l) (y : Fin n → Nonzero l) : Prop :=
  Function.Bijective x ∧ ∀ z, #{j | y j = z} = q

/-- The table with a one where the dot product is one modulo two. -/
def dots {l m n : ℕ} (x : Fin m → Nonzero l) (y : Fin n → Nonzero l) (i : Fin m) (j : Fin n) : Bool :=
  decide ((x i).1 ⬝ᵥ (y j).1 = 1)

/-- F: the tables obtained from H₀ by permuting the columns. -/
def Orbit {m n : ℕ} (H₀ H : Fin m → Fin n → Bool) : Prop := ∃ τ : Equiv.Perm (Fin n), H = fun i j => H₀ i (τ j)

/-- The table is regular with density (m + 1) / (2m), two different rows have n (m + 1) / (4m) ones in common, Δ = 0, T T^t is
v / (m - 1) on the vectors of sum zero and zero on the constants (so all m - 1 nonzero squared singular values are v / (m - 1)),
and τ_6 ≤ m / n^3. -/
theorem table {l m n q : ℕ} (hl : 2 ≤ l) (hq : 1 ≤ q) (x : Fin m → Nonzero l) (y : Fin n → Nonzero l) (h : Labels q x y) :
    m = 2 ^ l - 1 ∧ n = q * m ∧ Regular (q * 2 ^ (l - 1)) (2 ^ (l - 1)) (dots x y) ∧
    density n (q * 2 ^ (l - 1)) = (m + 1) / (2 * m) ∧
    (∀ i i', i ≠ i' → (#{j | dots x y i j = true ∧ dots x y i' j = true} : ℝ) = n * (m + 1) / (4 * m)) ∧
    Δ (q * 2 ^ (l - 1)) (dots x y) = 0 ∧
    (∀ z : Fin m → ℝ, ∑ i, z i = 0 → (T (q * 2 ^ (l - 1)) (dots x y) * (T (q * 2 ^ (l - 1)) (dots x y))ᵀ) *ᵥ z =
      (v m n (q * 2 ^ (l - 1)) / (m - 1)) • z) ∧
    (T (q * 2 ^ (l - 1)) (dots x y) * (T (q * 2 ^ (l - 1)) (dots x y))ᵀ) *ᵥ (fun _ => 1) = 0 ∧
    tau (q * 2 ^ (l - 1)) (dots x y) 3 ≤ m / n ^ 3 := by
  have hc : ∀ z, #{j | y j = z} = q := fun z => by convert h.2 z
  obtain ⟨s1, s2, s3⟩ := _root_.DiagonalSharp.sizes hl h.1 hc
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := _root_.DiagonalSharp.dots_facts hq hl h.1 hc
  have reg := _root_.DiagonalSharp.dots_regular hl h.1 hc
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast f1
  have m0 : (m : ℝ) ≠ 0 := by linarith
  have gr : T (q * 2 ^ (l - 1)) (dots x y) * (T (q * 2 ^ (l - 1)) (dots x y))ᵀ =
      (v m n (q * 2 ^ (l - 1)) / (m - 1)) • _root_.DiagonalSharp.proj m := f5
  have act : ∀ z : Fin m → ℝ, _root_.DiagonalSharp.proj m *ᵥ z = fun i => z i - 1 / m * ∑ i, z i := by
    intro z; funext i
    simp only [Matrix.mulVec, dotProduct, _root_.DiagonalSharp.proj, Matrix.of_apply, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, ← mul_sum]
  have t := _root_.DiagonalSharp.tau_facts hq hl h.1 hc
  refine ⟨by omega, s3, reg, f3, ?_, ?_, ?_, ?_, t.2⟩
  · intro i i' ne
    have p := _root_.DiagonalSharp.pair_sum h.1.1 hc ne
    have e : ∑ j, (if dots x y i j then (1 : ℝ) else 0) * (if dots x y i' j then (1 : ℝ) else 0) =
        #{j | dots x y i j = true ∧ dots x y i' j = true} := by
      rw [card_filter]; push_cast
      refine sum_congr rfl fun j _ => ?_
      by_cases a : dots x y i j = true <;> by_cases b : dots x y i' j = true <;> simp [a, b]
    have L : (2 : ℝ) ^ l = m + 1 := by exact_mod_cast s1.symm
    rw [← e]; refine Eq.trans p ?_
    rw [L, s3]; push_cast; field_simp
  · show tau _ _ 2 - v _ _ _ ^ 2 / ((m : ℝ) - 1) = 0
    exact sub_eq_zero.2 t.1
  · intro z hz
    rw [gr, Matrix.smul_mulVec, act]
    simp only [hz, mul_zero, sub_zero]
  · rw [gr, Matrix.smul_mulVec, act]
    funext i
    simp only [Pi.smul_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, Pi.zero_apply]
    field_simp; simp

/-- Sharpness: M(F) = 1 - v^2/(4n) + O(m/n^3) with an absolute constant. -/
theorem sharp (hw : HansonWrightStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (l m n q : ℕ), 2 ≤ l → 1 ≤ q →
    ∀ (x : Fin m → Nonzero l) (y : Fin n → Nonzero l), Labels q x y → ∀ π : Fin m ↪ Fin n,
      |M (q * 2 ^ (l - 1)) (2 ^ (l - 1)) π (Orbit (dots x y)) - (1 - v m n (q * 2 ^ (l - 1)) ^ 2 / (4 * n))| ≤ C * (m / n ^ 3) := by
  obtain ⟨C, C0, h⟩ := _root_.DiagonalSharp.dots_sharp hw
  exact ⟨C, C0, fun l m n q hl hq x y hxy π => (h l m n q hq hl x hxy.1 y (fun z => by convert hxy.2 z)).2.2 π⟩

/-- As m grows the error is smaller than the decrease, whatever the ratio m / n is. -/
theorem decrease (hw : HansonWrightStatement) (ε : ℝ) (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ (l m n q : ℕ), 2 ≤ l → 1 ≤ q → m₀ ≤ m →
    ∀ (x : Fin m → Nonzero l) (y : Fin n → Nonzero l), Labels q x y → ∀ π : Fin m ↪ Fin n,
      |M (q * 2 ^ (l - 1)) (2 ^ (l - 1)) π (Orbit (dots x y)) - (1 - v m n (q * 2 ^ (l - 1)) ^ 2 / (4 * n))| ≤
        ε * (v m n (q * 2 ^ (l - 1)) ^ 2 / (4 * n)) := by
  obtain ⟨C, C0, h⟩ := sharp hw
  obtain ⟨N, hN⟩ := exists_nat_ge (16 * C / ε)
  refine ⟨N, fun l m n q hl hq hm x y hxy π => (h l m n q hl hq x y hxy π).trans ?_⟩
  obtain ⟨f1, f2, f3, f4, -⟩ := _root_.DiagonalSharp.dots_facts hq hl hxy.1 (fun z => by convert hxy.2 z)
  have f4 : v m n (q * 2 ^ (l - 1)) = ((m : ℝ) - 1) / (m + 1) * (m / n) := f4
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast f1
  have mn : (m : ℝ) ≤ n := by exact_mod_cast f2
  have n0 : (0 : ℝ) < n := by linarith
  have big : 16 * C / ε ≤ m := hN.trans (by exact_mod_cast hm)
  rw [div_le_iff₀ hε] at big
  have half : 1 / 2 * ((m : ℝ) / n) ≤ v m n (q * 2 ^ (l - 1)) := by
    have g : (1 : ℝ) / 2 ≤ ((m : ℝ) - 1) / (m + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    rw [f4]; exact mul_le_mul_of_nonneg_right g (by positivity)
  calc C * ((m : ℝ) / n ^ 3) = (16 * C) * (m / (16 * n ^ 3)) := by field_simp
    _ ≤ (m * ε) * (m / (16 * n ^ 3)) := by gcongr
    _ = ε * ((1 / 2 * ((m : ℝ) / n)) ^ 2 / (4 * n)) := by field_simp; norm_num
    _ ≤ _ := by gcongr

end FiniteMath.Verification.DiagonalSharp

#print axioms FiniteMath.Verification.DiagonalSharp.table
#print axioms FiniteMath.Verification.DiagonalSharp.sharp
#print axioms FiniteMath.Verification.DiagonalSharp.decrease
