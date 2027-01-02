module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Review.SquaresPatternsProof.Rows

@[expose] public section

/-! # Pattern frequencies, and completions with the same null line

Companion to Paper 8, What makes a dense random regular digraph singular?, the lemma on patterns.
X is uniform among the binary tables of order n with all line sums a = pn, η ≤ p ≤ 1 - η, and H is the
binary entropy with the natural logarithm. An event is negligible if its probability is at most
exp(-nH - cn) for some c > 0 and all large n. Here c and the cutoff depend on η, h, γ only. -/

noncomputable section
namespace FiniteMath.Verification.SquaresPatterns
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank deficiency D = m - rk X, with the rank over the reals. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- Some minor of order n - 2 of Z = X - p vanishes. -/
def MinorVanishes {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin (n - 2) ↪ Fin n, (Matrix.of fun i j => (if X (r i) (c j) then (1 : ℝ) else 0) - p).det = 0

/-- The event E: D = 1 and every minor of order n - 2 of Z is nonzero. -/
def Core {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  deficiency X = 1 ∧ ¬ MinorVanishes p X
/-- The transposed table. -/
def transposed {n : ℕ} (X : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun j i => X i j

/-- Among any h distinct rows every pattern has a frequency within γ of its value for independent
bits, which are one with probability p. -/
def TypicalRows {n : ℕ} (h : ℕ) (γ p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∀ (ρ : Fin h ↪ Fin n) (t : Fin h → Bool),
    |(#{k | ∀ l, X (ρ l) k = t l} : ℝ) / n - ∏ l, if t l then p else 1 - p| ≤ γ

/-- The right null space over the reals. -/
def nullSpace {n : ℕ} (X : Fin n → Fin n → Bool) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).mulVecLin

/-- For any three row positions every regular table with the same other rows and the same right null
line arises by a permutation of the three rows. -/
def OnlyPermutations {n : ℕ} (a : ℕ) (X : Fin n → Fin n → Bool) : Prop :=
  ∀ (ρ : Fin 3 ↪ Fin n) (Y : Fin n → Fin n → Bool), Regular a a Y → (∀ i, (∀ m, i ≠ ρ m) → Y i = X i) →
    nullSpace Y = nullSpace X → ∃ σ : Equiv.Perm (Fin 3), ∀ m, Y (ρ m) = X (ρ (σ m))

/-- It is negligible that the event E holds and some h distinct rows, or some h distinct columns, have
a pattern frequency that is off by more than γ. -/
theorem patterns {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => Core p X ∧ ¬ TypicalRows h γ p X) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) ∧
        pr n n a a (fun X => Core p X ∧ ¬ TypicalRows h γ p (transposed X)) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨c₁, h1, n₁, H1⟩ := SquaresCt.patterns_rows hη hη1 hγ h
  obtain ⟨c₂, h2, n₂, H2⟩ := SquaresCt.patterns_cols hη hη1 hγ h
  have mono : ∀ (c' : ℝ) (n : ℕ) (H : ℝ), min c₁ c₂ ≤ c' → Real.exp (-(n * H) - c' * n) ≤ Real.exp (-(n * H) - min c₁ c₂ * n) := by
    intro c' n H h; gcongr
  have conv : ∀ (n : ℕ) (p : ℝ) (X : Fin n → Fin n → Bool), ¬ TypicalRows h γ p X → SquaresCt.BadRows h γ p X := by
    intro n p X hX
    unfold TypicalRows at hX
    push Not at hX
    obtain ⟨ρ, t, ht⟩ := hX
    exact ⟨ρ, t, ht⟩
  refine ⟨min c₁ c₂, by positivity, max n₁ n₂, fun n hn p p1 p2 a ha => ⟨?_, ?_⟩⟩
  · exact le_trans (MarginPairs.pr_mono fun X _ hX => ⟨hX.1, conv _ _ _ hX.2⟩) (le_trans (H1 n (by omega) p p1 p2 a ha) (mono _ _ _ (min_le_left _ _)))
  · exact le_trans (MarginPairs.pr_mono fun X _ hX => ⟨hX.1, conv _ _ _ hX.2⟩) (le_trans (H2 n (by omega) p p1 p2 a ha) (mono _ _ _ (min_le_right _ _)))

/-- It is negligible that the event E holds and some other completion of three rows with the same
right null line is not a permutation of them. -/
theorem permutations {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => Core p X ∧ ¬ OnlyPermutations a X) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨c, c0, n₀, H⟩ := SquaresCt.others_rare hη hη1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 a ha => le_trans (MarginPairs.pr_mono fun X _ hX => ⟨hX.1, ?_⟩) (H n hn p p1 p2 a ha)⟩
  have h := hX.2
  unfold OnlyPermutations at h
  push Not at h
  obtain ⟨ρ, Y, rY, off, ker, no⟩ := h
  refine ⟨ρ, Y, rY, off, fun x hx i => ?_, fun ⟨σ, hσ⟩ => by obtain ⟨m, hm⟩ := no σ; exact hm (hσ m)⟩
  have : x ∈ nullSpace X := LinearMap.mem_ker.2 (funext hx)
  rw [← ker] at this
  exact congrFun (LinearMap.mem_ker.1 this) i

end FiniteMath.Verification.SquaresPatterns
