module

public import Review.Tikhomirov.Defs

@[expose] public section

/-!
# Proposition 4.10 as a statement

`Statements.lean` (tranche 1) states Theorem 4.2, Corollary 4.3, Lemma 4.4 and
Proposition 4.5 of the paper. This file adds Proposition 4.10 (label
`prop: refinement`, TeX 1223-1246), which the proof of Theorem 4.2 combines
with Proposition 4.5. A definition asserts nothing; see `README.md` for what is
proved.
-/

namespace Tikhomirov.Statements

open Finset

noncomputable section

/-- "A disjoint union of integer intervals of cardinality at least `N` each"
(TeX 1235-1236), with at least one interval. -/
def IsIntervalUnion (N : ℕ) (S : Finset ℤ) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → ℤ), 0 < k ∧
    S = Finset.univ.biUnion (fun j => Finset.Icc (a j) (b j)) ∧
    (∀ i j, i ≠ j → Disjoint (Finset.Icc (a i) (b i)) (Finset.Icc (a j) (b j))) ∧
    ∀ j, N ≤ (Finset.Icc (a j) (b j)).card

/-- **Proposition 4.10** (TeX 1223-1246). For `p ∈ (0, 1/2]`, `ε ∈ (0, 1)`,
`R̃ ≥ 1`, `L₀ ≥ 16 R̃` and `M ≥ 1` there are `n₀` and `η ∈ (0, 1)` such that:
for `L₀ ≥ L ≥ 16 R̃`, `n ≥ n₀`, `N ≤ 2^n`, a non-negative `g` with `‖g‖₁ = 1`,
`log₂ g` `η`-Lipschitz, `∑_{t ∈ I} g(t) ≤ R̃/√n` on every integer interval `I`
of cardinality `N`, and `‖g‖_∞ ≤ L/(N√n)`; and for independent `X_i`,
`i ≤ ⌊εn⌋`, each uniform on a disjoint union of integer intervals of
cardinality at least `N` each: with `g̃(t) = E_b g(t + ∑ b_i X_i)`,
`P{‖g̃‖_∞ > (p/√2 + 1 - p) L/(N√n)} ≤ exp(-M n)`.

`N ≥ 1` is added (the paper has `N ∈ ℕ`). The bound `‖g‖_∞ ≤ L/(N√n)` is
written pointwise, `g ≥ 0`. -/
def refinement : Prop :=
  ∀ p ε R L₀ M : ℝ, 0 < p → p ≤ 1 / 2 → 0 < ε → ε < 1 → 1 ≤ R → 16 * R ≤ L₀ → 1 ≤ M →
    ∃ (n₀ : ℕ) (η : ℝ), 0 < η ∧ η < 1 ∧
      ∀ L : ℝ, 16 * R ≤ L → L ≤ L₀ →
      ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → N ≤ 2 ^ n →
      ∀ g : ℤ → ℝ, IsL1Density g → LogLipschitz η g →
        (∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), g t ≤ R / Real.sqrt n) →
        (∀ t, g t ≤ L / (N * Real.sqrt n)) →
      ∀ B : Fin ⌊ε * n⌋₊ → Finset ℤ, (∀ i, IsIntervalUnion N (B i)) →
        prob (unifBox B)
            (fun X => (p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n)
              < linfNorm (bernAvg p g fun i => (X i : ℤ)))
          ≤ Real.exp (-(M * n))

end

end Tikhomirov.Statements
