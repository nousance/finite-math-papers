module

public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Tensorization

@[expose] public section

/-!
# Lemma 3.5 from the concentration bound for unit vectors

The paper proves Lemma 3.5 (TeX 392-400) in two steps (TeX 401-416): the
claim `L(∑ b_i x_i, r) ≤ 1 - p` for some `r = r(p) > 0` and all unit `x`
(`Statements.bernoulliLevyBound`, TeX 403-407), and then the second assertion
of the tensorization lemma applied to the rows of the matrix. This file
formalizes the second step: `Statements.bernoulliLevyBound` implies
`Statements.auxSingleVector`, with `γ = r / 2`. The first step is not proved
in this tranche.

`shiftMat_mulVec` records that the `k`-th coordinate of `(B + s 1 1ᵀ) x` is
`∑_j b_{kj} x_j + s ∑_j x_j`, a function of the `k`-th row; rows are the
independent coordinates of `bernMat`.
-/

namespace Tikhomirov

open Finset

noncomputable section

theorem shiftMat_mulVec {m n : ℕ} (s : ℝ) (M : Fin m → Fin n → Bool) (x : Fin n → ℝ)
    (k : Fin m) : (shiftMat s M).mulVec x k = bsum x (M k) + s * ∑ j, x j := by
  simp only [shiftMat, Matrix.mulVec, dotProduct, Matrix.of_apply, bsum]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Step two of the paper's proof of Lemma 3.5 (TeX 414-415): the claim of
TeX 403-407 and the tensorization lemma give Lemma 3.5. -/
theorem auxSingleVector_of_bernoulliLevyBound (h : Statements.bernoulliLevyBound) :
    Statements.auxSingleVector := by
  intro p hp0 hp1
  obtain ⟨r, hr, hlevy⟩ := h p hp0 hp1
  refine ⟨r / 2, by positivity, ?_⟩
  intro ε hε0 hε1 n hn s x hx
  have hlawV : IsLaw (bernVec p (Fin n)) := isLaw_bernVec hp0.le (by linarith) (Fin n)
  have hτ : (0 : ℝ) < 1 - p := by linarith
  -- each row: `P{|⟨row, x⟩ + s Σ x| ≤ r} ≤ 1 - p`
  have hrow : ∀ _k : Fin (n - 1),
      prob (bernVec p (Fin n)) (fun v => |bsum x v + s * ∑ j, x j| ≤ r) ≤ 1 - p := by
    intro _
    have h1 : prob (bernVec p (Fin n)) (fun v => |bsum x v + s * ∑ j, x j| ≤ r)
        = prob (bernVec p (Fin n)) (fun v => |bsum x v - (-(s * ∑ j, x j))| ≤ r) :=
      prob_congr _ fun v => by rw [sub_neg_eq_add]
    rw [h1]
    exact (prob_le_levy _ _ _ _).trans (hlevy n x hx)
  have hT := tensorization_two_holds (n - 1) (fun _ => Fin n → Bool)
    (fun _ => bernVec p (Fin n)) (fun _ => hlawV)
    (fun _ v => bsum x v + s * ∑ j, x j) r (1 - p) hr hτ hrow ε hε0 hε1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast] at hT
  have hexp : (n : ℝ) - 1 - ε * ((n : ℝ) - 1) = ((n : ℝ) - 1) * (1 - ε) := by ring
  rw [hexp] at hT
  refine le_trans ?_ hT
  refine prob_mono (isLaw_bernMat hp0.le (by linarith) _ _).nonneg fun M hM => ?_
  have hvec : (fun k => bsum x (M k) + s * ∑ j, x j) = (shiftMat s M).mulVec x := by
    funext k
    rw [shiftMat_mulVec]
  rw [hvec]
  refine hM.trans ?_
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : Real.sqrt (ε * n) ≤ 2 * Real.sqrt (ε * ((n : ℝ) - 1)) := by
    have h5 : ε * n ≤ 2 ^ 2 * (ε * ((n : ℝ) - 1)) := by nlinarith
    calc Real.sqrt (ε * n) ≤ Real.sqrt (2 ^ 2 * (ε * ((n : ℝ) - 1))) := Real.sqrt_le_sqrt h5
      _ = 2 * Real.sqrt (ε * ((n : ℝ) - 1)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  nlinarith

end

end Tikhomirov
