module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.DiagonalRepeatedProof.Final

@[expose] public section

/-! # Repeated rows in a square

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 5.1. A regular table is a binary n x n matrix with n/2
ones in every row and column, chosen uniformly. For even t the event F says that the first t/2 rows coincide and that the next t/2
rows are their complement. For t → ∞ and t = o(n) it has probability exp(-L) with L ~ t n log 2, and prescribing ones in n
positions, one in each row and column, increases it by the factor 1 + (1 + o(1)) t^2 / (4 n^2). An asymptotic statement for
t → ∞, t = o(n) is written with ε > 0 and the ranges t ≥ t₀(ε), t ≤ κ(ε) n. The Hanson-Wright inequality, a cited theorem, is an
explicit hypothesis of the last statement only. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalRepeated
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The event Z: ones in the positions (i, π i), one per row in distinct columns. -/
def Prescribed {m n : ℕ} (π : Fin m ↪ Fin n) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H i (π i) = true

/-- M(F) = pr(F | Z) / pr(F). -/
def M {m n : ℕ} (d e : ℕ) (π : Fin m ↪ Fin n) (F : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  pr m n d e (fun H => F H ∧ Prescribed π H) / pr m n d e (Prescribed π) / pr m n d e F

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- The event F: the first t/2 rows coincide and the next t/2 rows are their complement. -/
def Repeated {n : ℕ} (t : ℕ) (H : Fin n → Fin n → Bool) : Prop :=
  (∀ i i' : Fin n, (i : ℕ) < t / 2 → (i' : ℕ) < t / 2 → H i = H i') ∧
    ∀ i i' : Fin n, (i : ℕ) < t / 2 → t / 2 ≤ (i' : ℕ) → (i' : ℕ) < t → ∀ j, H i' j = !H i j

/-- Under F the first t requirements on the diagonal hold with probability C(n - t, (n - t)/2) / C(n, n/2). -/
theorem first_requirements {n t : ℕ} (hn : Even n) (ht : Even t) (h2 : 2 ≤ t) (htn : t < n) (hF : 0 < pr n n (n / 2) (n / 2) (Repeated t)) :
    pr n n (n / 2) (n / 2) (fun H => Repeated t H ∧ ∀ i : Fin n, (i : ℕ) < t → H i i = true) / pr n n (n / 2) (n / 2) (Repeated t) =
      ((n - t).choose ((n - t) / 2) : ℝ) / n.choose (n / 2) := by
  obtain ⟨s, rfl⟩ := ht
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨q, rfl⟩ : ∃ q, r = s + q := ⟨r - s, by omega⟩
  have en : s + q + (s + q) = s + s + (q + q) := by ring
  have eh : (s + q + (s + q)) / 2 = s + q := by omega
  rw [eh] at hF ⊢
  have e3 : s + q + (s + q) - (s + s) = q + q := by omega
  have e4 : (q + q) / 2 = q := by omega
  rw [e3, e4]
  revert hF
  rw [en]
  intro hF
  exact _root_.DiagonalRepeated.first_part (by omega) hF

/-- L ~ t n log 2, where pr(F) = exp(-L). -/
theorem rarity (ε : ℝ) (hε : 0 < ε) : ∃ (t₀ : ℕ) (κ : ℝ), 0 < κ ∧ ∀ n t : ℕ, Even n → Even t → t₀ ≤ t → (t : ℝ) ≤ κ * n →
    0 < pr n n (n / 2) (n / 2) (Repeated t) ∧
      |-Real.log (pr n n (n / 2) (n / 2) (Repeated t)) / (t * n * Real.log 2) - 1| ≤ ε := by
  obtain ⟨t₀, κ, κ0, κ1, t1, h⟩ := _root_.DiagonalRepeated.rarity ε hε
  refine ⟨t₀, κ, κ0, fun n t hn ht h1 h2 => ?_⟩
  have hR : (t : ℝ) ≤ 1 / 4 * n := h2.trans (by gcongr)
  have hN : 4 * t ≤ n := by
    have : (4 * t : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨s, rfl⟩ := ht
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨q, rfl⟩ : ∃ q, r = s + q := ⟨r - s, by omega⟩
  have en : s + q + (s + q) = s + s + (q + q) := by ring
  have eh : (s + q + (s + q)) / 2 = s + q := by omega
  rw [eh]
  revert h2
  rw [en]
  intro h2
  exact h s q h1 h2 (by omega)

/-- M(F) = 1 + (1 + o(1)) t^2 / (4 n^2). -/
theorem increase (hw : HansonWrightStatement) (ε : ℝ) (hε : 0 < ε) : ∃ (t₀ : ℕ) (κ : ℝ), 0 < κ ∧ ∀ n t : ℕ, Even n → Even t →
    t₀ ≤ t → (t : ℝ) ≤ κ * n → ∀ π : Fin n ↪ Fin n,
      |M (n / 2) (n / 2) π (Repeated t) - (1 + t ^ 2 / (4 * n ^ 2))| ≤ ε * (t ^ 2 / (4 * n ^ 2)) := by
  obtain ⟨t₀, κ, κ0, κ1, t1, h⟩ := _root_.DiagonalRepeated.final hw ε hε
  refine ⟨t₀, κ, κ0, fun n t hn ht h1 h2 => ?_⟩
  have hR : (t : ℝ) ≤ 1 / 4 * n := h2.trans (by gcongr)
  have hN : 4 * t ≤ n := by
    have : (4 * t : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨s, rfl⟩ := ht
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨q, rfl⟩ : ∃ q, r = s + q := ⟨r - s, by omega⟩
  have en : s + q + (s + q) = s + s + (q + q) := by ring
  have eh : (s + q + (s + q)) / 2 = s + q := by omega
  rw [eh]
  revert h2
  rw [en]
  intro h2
  exact h s q h1 h2 (by omega)

end FiniteMath.Verification.DiagonalRepeated

#print axioms FiniteMath.Verification.DiagonalRepeated.first_requirements
#print axioms FiniteMath.Verification.DiagonalRepeated.rarity
#print axioms FiniteMath.Verification.DiagonalRepeated.increase
