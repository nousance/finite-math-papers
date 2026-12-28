module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmTextAttainProof.Remarks

@[expose] public section

/-! # Fixed alphabets: the attainment part of Proposition 9.1

Paper 11, Section 9.2. This folder contains ONLY the lower half of the second part of
Proposition 9.1 ("weighted finite grids"): for alphabets containing zero the exponent `F(n,t)` is
attained. The upper bound of the proposition is not stated here. The remarks on alphabets without
zero at the end of the section are included. No outside theorem is assumed. -/

noncomputable section
namespace FiniteMath.Verification.SymmTextAttain
open Finset Matrix

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- The complex matrices with `Aᵀ = εA` (ordinary transpose), with the entry at each strict upper
position `(i,j)` in its own set `A i j` and the diagonal entry at `i` in the set `D i`. -/
def Admissible {n : ℕ} (ε : ℂ) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | Mᵀ = ε • M ∧ (∀ i j, i < j → M i j ∈ A i j) ∧ ∀ i, M i i ∈ D i}

/-- Attainment in Proposition 9.1: exactly `a` choices at each strict upper position, including
zero, and a diagonal that permits zero. The base-`a` logarithm of the count is at least
`F(n,t) - K n t ω_t`, up through rank `t`, and at rank `t` except for exact odd rank of alternating
matrices. The constant depends on nothing, not even on `a` or on the alphabet. -/
theorem attained : ∃ K : ℝ, ∀ (n t a : ℕ) (ε : ℂ) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ),
    2 ≤ t → t ≤ n → 2 ≤ a → (ε = 1 ∨ ε = -1) → (∀ i j, i < j → (A i j).card = a ∧ 0 ∈ A i j) →
    (∀ i, 0 ∈ D i) →
    (0 < {M ∈ Admissible ε A D | M.rank ≤ t}.ncard ∧
      lead n t - K*((n:ℝ)*t*omega t) ≤ Real.logb a {M ∈ Admissible ε A D | M.rank ≤ t}.ncard) ∧
    (ε = 1 ∨ Even t →
      0 < {M ∈ Admissible ε A D | M.rank = t}.ncard ∧
      lead n t - K*((n:ℝ)*t*omega t) ≤ Real.logb a {M ∈ Admissible ε A D | M.rank = t}.ncard) := by
  refine ⟨8, fun n t a ε A D ht htn ha hε hA hD => ?_⟩
  have h := FiniteMath.SymmText.attained ha ht htn ε hε A D hA hD
  have l := FiniteMath.SymmText.loss (n := n) ht
  change (n:ℝ) ≤ 2*((n:ℝ)*t*omega t) at l
  refine ⟨?_, fun hp => ?_⟩
  · obtain ⟨h1, h2⟩ := FiniteMath.SymmText.logb_lower ha h.2
    exact ⟨h1, le_trans (by change _ ≤ lead n t - 4*n; linarith) h2⟩
  · obtain ⟨h1, h2⟩ := FiniteMath.SymmText.logb_lower ha (h.1 hp)
    exact ⟨h1, le_trans (by change _ ≤ lead n t - 4*n; linarith) h2⟩

/-- The lower half of the last display: alternating matrices with entries `-1, 0, 1`. -/
theorem ternary : ∃ K : ℝ, ∀ n t : ℕ, 2 ≤ t → t ≤ n →
    0 < {M : Matrix (Fin n) (Fin n) ℤ | Mᵀ = -M ∧ (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
      (M.map (Int.cast : ℤ → ℂ)).rank ≤ t}.ncard ∧
    lead n t - K*((n:ℝ)*t*omega t) ≤ Real.logb 3
      {M : Matrix (Fin n) (Fin n) ℤ | Mᵀ = -M ∧ (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
        (M.map (Int.cast : ℤ → ℂ)).rank ≤ t}.ncard := by
  refine ⟨8, fun n t ht htn => ?_⟩
  have h := FiniteMath.SymmText.ternary_lower ht htn
  have l := FiniteMath.SymmText.loss (n := n) ht
  change (n:ℝ) ≤ 2*((n:ℝ)*t*omega t) at l
  obtain ⟨h1, h2⟩ := FiniteMath.SymmText.logb_lower (a := 3) (by norm_num) h
  exact ⟨h1, le_trans (by change _ ≤ lead n t - 4*n; linarith) (by exact_mod_cast h2)⟩

/-- A common `a`-element alphabet, which need not contain zero, in the free symmetric model:
the exponent is attained up through rank `t`. -/
theorem shifted : ∃ K : ℝ, ∀ (n t a : ℕ) (Γ : Finset ℂ), 2 ≤ t → t ≤ n → 2 ≤ a → Γ.card = a →
    0 < {M ∈ Admissible 1 (fun _ _ : Fin n => Γ) (fun _ => Γ) | M.rank ≤ t}.ncard ∧
    lead n t - K*((n:ℝ)*t*omega t) ≤
      Real.logb a {M ∈ Admissible 1 (fun _ _ : Fin n => Γ) (fun _ => Γ) | M.rank ≤ t}.ncard := by
  refine ⟨10, fun n t a Γ ht htn ha hΓ => ?_⟩
  have h := FiniteMath.SymmText.shifted ha ht htn Γ hΓ
  have l := FiniteMath.SymmText.loss (n := n) ht
  change (n:ℝ) ≤ 2*((n:ℝ)*t*omega t) at l
  obtain ⟨h1, h2⟩ := FiniteMath.SymmText.logb_lower ha h
  exact ⟨h1, le_trans (by change _ ≤ lead n t - 5*n; linarith) h2⟩

/-- With only `±1` above the diagonal, a hollow symmetric or an alternating matrix has rank at
least `n - 1`. -/
theorem signs_rank (n : ℕ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M ∈ Admissible ε (fun _ _ => {1, -1}) (fun _ => {0})) : n - 1 ≤ M.rank := by
  obtain ⟨h1, h2, h3⟩ := hM
  refine FiniteMath.SymmText.signs_rank M (fun i => by simpa using h3 i) fun i j h => ?_
  rcases lt_or_gt_of_ne h with h | h
  · simpa using h2 i j h
  · have e := congrFun (congrFun h1 j) i
    rw [transpose_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [e]
    have := h2 j i h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases hε with rfl | rfl <;> rcases this with h | h <;> simp [h]

end FiniteMath.Verification.SymmTextAttain
