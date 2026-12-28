module

public import Review.ExpansionProjection.Cover

@[expose] public section

/-!
# The external covering hypothesis used in Section 15

We use the fair-sign specialization of the threshold cap, (5.3) and
(5.5) of Hu, Song and Wu, Lemma 5.3, with D = 2. The law at zero
density assigns each sign probability one half. The integer-center
concentration estimate (5.4) is unnecessary. The all-center estimate
for the original real vector follows from its threshold.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Finset Tikhomirov _root_.RareZero _root_.RareZero.Projection

/-- Centers supplied for one half-open threshold interval (T/2,T]. -/
def HSWCenters (α ν L C M T : ℝ) (n : ℕ) : Prop :=
  ∃ Y : Finset (Fin n → ℤ),
    (Y.card : ℝ) ≤ Real.exp (-(M * n)) * (C * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n ∧
    ∀ x ∈ Incomp n α ν, T/2 < ternaryThreshold 0 x L → ternaryThreshold 0 x L ≤ T →
      ∃ y ∈ Y, ∀ i, |(y i : ℝ) - Real.sqrt n / ternaryThreshold 0 x L * x i| ≤ 1

/-- The constants L and C precede the arbitrarily large saving M. -/
def HSWCover : Prop :=
  ∀ α ν : ℝ, 0 < α → α ≤ 1/4 → 0 < ν → ν ≤ 1/2 →
  ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M →
    ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ Incomp n α ν, ternaryThreshold 0 x L ≤ ν / Real.sqrt n) ∧
      ∀ T : ℝ, 0 < T → T ≤ ν/4 →
        ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) ≤ 2^n / ((n:ℝ)+1)^2 →
          HSWCenters α ν L C M T n

namespace HSW

/-- The threshold in (15.1) at polynomial degree two. -/
def cutoff (n : ℕ) : ℝ := ((n:ℝ)+1)^2 * (1/2)^n

def level {m n : ℕ} (V : Target m) (α ν L T : ℝ) (A : Fin m → Fin n → Option Bool) : Prop :=
  ∃ x ∈ Incomp n α ν, WithLp.toLp 2 ((ternaryRealMat A).mulVec x) ∈ V ∧
    T/2 < ternaryThreshold 0 x L ∧ ternaryThreshold 0 x L ≤ T

def high {m n : ℕ} (V : Target m) (α ν L : ℝ) (A : Fin m → Fin n → Option Bool) : Prop :=
  ∃ x ∈ Incomp n α ν, WithLp.toLp 2 ((ternaryRealMat A).mulVec x) ∈ V ∧
    cutoff n < ternaryThreshold 0 x L

end HSW

end FiniteMath.Boundary.Converse
end
