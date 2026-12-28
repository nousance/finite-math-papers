module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
public import Review.LawExtraProof.SupportLimit

@[expose] public section

/-! Paper 2, the limit of the section "Two ways to break one symmetry": a new letter appears while a sign
symmetry breaks. The proof file does not import the statement file. The statement was prepared
by the same project as the proof. -/

noncomputable section
namespace FiniteMath.Verification.LawSupport
open Finset Filter Matrix
open scoped Classical Topology

/-- The four letters `0, 1, -1, 2`. -/
def letters : Fin 4 → ℂ := ![0, 1, -1, 2]

/-- Their masses `b, a+v, a-v, u`, where `a = (1-b-u)/2`. -/
def masses (b u v : ℝ) : Fin 4 → ℝ := ![b, (1 - b - u) / 2 + v, (1 - b - u) / 2 - v, u]

/-- The probability of an event for an `n` by `n` matrix with independent entries of these masses. -/
def prob (m : Fin 4 → ℝ) {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ → Prop) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) (Fin 4), if E (X.map letters) then ∏ i, ∏ j, m (X i j) else 0

/-- The probability that `k+1` independent entries agree. -/
def collision (m : Fin 4 → ℝ) (k : ℕ) : ℝ := ∑ x, m x ^ (k + 1)

/-- The limit, where `a₀ = (1-b)/2` and `C` is the collision probability of the limit law. -/
def limit (b t w : ℝ) (k : ℕ) : ℝ :=
  1 + ∑ j ∈ Icc 1 k, (k.choose j : ℝ) *
    Real.exp (-(w + 4 * ((1 - b) / 2) ^ (k - 1) * j * (k + 1 - j) * t) /
      (b ^ (k + 1) + 2 * ((1 - b) / 2) ^ (k + 1)))

/-- Both the tail and exact corank, divided by the terms for `k+1` equal rows or columns at the current law,
have this limit. -/
theorem two_ways (k : ℕ) (hk : 0 < k) (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 3) (u v : ℕ → ℝ) (t w : ℝ)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n) (hv : Tendsto (fun n : ℕ => n * v n ^ 2) atTop (𝓝 t))
    (hw : Tendsto (fun n : ℕ => n * u n ^ (k + 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => prob (masses b (u n) (v n)) (fun M : Matrix (Fin n) (Fin n) ℂ => M.rank + k ≤ n) /
      (2 * (n.choose (k + 1) : ℝ) * collision (masses b (u n) (v n)) k ^ n)) atTop (𝓝 (limit b t w k)) ∧
    Tendsto (fun n : ℕ => prob (masses b (u n) (v n)) (fun M : Matrix (Fin n) (Fin n) ℂ => M.rank + k = n) /
      (2 * (n.choose (k + 1) : ℝ) * collision (masses b (u n) (v n)) k ^ n)) atTop (𝓝 (limit b t w k)) := by
  have h := FiniteMath.LawSupport.two_ways hk hb hb' hu hv hw
  have e (m : Fin 4 → ℝ) (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ → Prop) [DecidablePred E] :
      prob m E = ∑ X : Matrix (Fin n) (Fin n) (Fin 4),
        if E (X.map letters) then ∏ i, ∏ j, m (X i j) else 0 := by
    unfold prob
    refine sum_congr rfl fun X _ => ?_
    by_cases hE : E (X.map letters)
    · simp only [hE, ite_true]
    · simp only [hE, ite_false]
  simp only [e]
  exact h

end FiniteMath.Verification.LawSupport
