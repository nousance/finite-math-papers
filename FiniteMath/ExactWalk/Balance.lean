module

public import FiniteMath.ExactWalk.BalanceStep

@[expose] public section

/-!
# Diagonal balancing of two column bases

The bounded positive product of the two projection minors rules out any
unbounded sequence of multiplicative improvements. A scaling that cannot
be improved by the fixed factor has all required entries in [1/6, 5/6].
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}
  {C : Matrix (Fin t) J ℝ} {u v : Fin t ↪ J}

/-- For any factor g greater than one, some positive scaling has no
single-column rescaling improving the score by more than g. -/
theorem exists_stable_scaling (hu : goodBasis C u) (hv : goodBasis C v)
    {g : ℝ} (hg : 1 < g) :
    ∃ w : J → ℝ, (∀ i, 0 < w i) ∧ ∀ (j : J) (c : ℝ), 0 < c →
      balanceScore (C * diagonal w * diagonal (stretch j c)) u v ≤
        g * balanceScore (C * diagonal w) u v := by
  by_contra h
  have hstep {w : J → ℝ} (hw : ∀ i, 0 < w i) :
      ∃ (j : J) (c : ℝ), 0 < c ∧
        g * balanceScore (C * diagonal w) u v <
          balanceScore (C * diagonal w * diagonal (stretch j c)) u v := by
    by_contra! bad
    exact h ⟨w, hw, bad⟩
  have hl (n : ℕ) : ∃ w : J → ℝ, (∀ i, 0 < w i) ∧
      g ^ n * balanceScore C u v ≤ balanceScore (C * diagonal w) u v := by
    induction n with
    | zero =>
      refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨w, hw, hprev⟩ := ih
      obtain ⟨j, c, hc, hnext⟩ := hstep hw
      refine ⟨fun i => w i * stretch j c i,
        fun i => mul_pos (hw i) (stretch_pos j hc i), ?_⟩
      rw [← Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprev (zero_le_one.trans hg.le)).trans hnext.le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((Fintype.card (Equiv.Perm (Fin t)) : ℝ) ^ 2 / balanceScore C u v) hg
  obtain ⟨w, hw, hlarge⟩ := hl n
  exact ((div_lt_iff₀ (balanceScore_pos hu hv)).mp hn).not_ge
    (hlarge.trans (balanceScore_le (goodBasis_scaled hu hw) v))

/-- A positive diagonal column scaling balances every coordinate
belonging to exactly one of two specified bases. -/
theorem exists_balanced (hu : goodBasis C u) (hv : goodBasis C v) :
    ∃ w : J → ℝ, (∀ i, 0 < w i) ∧ ∀ i ∈ exposed u v,
      1/6 ≤ rowProj (C * diagonal w) i i ∧ rowProj (C * diagonal w) i i ≤ 5/6 := by
  obtain ⟨w, hw, hstable⟩ := exists_stable_scaling hu hv (by norm_num : (1 : ℝ) < 16/9)
  refine ⟨w, hw, ?_⟩
  intro i hi
  by_contra hbad
  obtain ⟨c, hc, hgain⟩ := balanceScore_gain
    (goodBasis_scaled hu hw) (goodBasis_scaled hv hw) hi hbad
  exact hgain.not_ge (hstable i c hc)

end LazyWalk.Exact
