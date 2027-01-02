module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Packing possible completions on three rows

The three residuals of a null vector from one completion evaluated against another
are integers. Their sum and their weighted sum vanish. The third residual is a
matrix of rank at most two because all the null vectors belong to a common plane.
The results are deterministic and do not include the probability estimates. -/

noncomputable section
namespace FiniteMath.Verification.RegularTriples

/-- Two equations force a large third residual. -/
theorem three_residuals (a b c x y z : ℤ) (hab : a ≠ b) (hs : x + y + z = 0)
    (hw : a * x + b * y + c * z = 0) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    z ≠ 0 ∧ |a - b| ≤ (Int.gcd (a - b) (a - c) : ℤ) * |z| := by
  sorry

/-- The factorization is a rank-at-most-two hypothesis, with no symmetry assumed. -/
theorem plane_bound {T : Type} [Fintype T] (R : T → T → ℝ) (M : ℕ)
    (hplane : ∃ f g x y : T → ℝ, ∀ i j, R i j = f i * x j + g i * y j)
    (hzero : ∀ i, R i i = 0) (hcap : ∀ i j, |R i j| ≤ (M : ℝ))
    (hprod : ∀ i j, i ≠ j → 1 ≤ |R i j| * |R j i|) :
    Fintype.card T ≤ 4 * M + 2 := by
  sorry

/-- Use one index per distinct right null line. The diagonal pairs the same
completion with itself. Off the diagonal at least one residual is nonzero.
The last bound uses the gap of the column index j, not that of the row i. -/
theorem completion_bound {T : Type} [Fintype T] (a b c : T → ℤ)
    (X Y Z : T → T → ℤ) (G L : ℕ)
    (hab : ∀ i, a i ≠ b i)
    (hdiv : ∀ i, Int.gcd (a i - b i) (a i - c i) ≤ G)
    (hs : ∀ i j, X i j + Y i j + Z i j = 0)
    (hw : ∀ i j, a i * X i j + b i * Y i j + c i * Z i j = 0)
    (hzero : ∀ i, Z i i = 0)
    (hne : ∀ i j, i ≠ j → X i j ≠ 0 ∨ Y i j ≠ 0 ∨ Z i j ≠ 0)
    (hplane : ∃ f g x y : T → ℝ, ∀ i j, (Z i j : ℝ) = f i * x j + g i * y j)
    (hcap : ∀ i j, |Z i j| ≤ (L : ℤ) * |a j - b j|) :
    Fintype.card T ≤ 4 * (G * L) + 2 := by
  sorry

/-- An actual family of integer tables. Outside three rows the entries are fixed.
Each right null vector has sum zero and is not killed by any other table.
These vectors lie in a common real plane. Each table has a left relation with
constant image. The gap at the first two removed rows controls the corresponding
right vector up to a scale H. Only the third row needs the entry bound. -/
theorem triple_bound {T I J : Type} [Fintype T] [Fintype I] [Fintype J]
    (X : T → I → J → ℤ) (a : T → I → ℤ) (z : T → J → ℤ)
    (r s t : I) (G H : ℕ)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hfixed : ∀ i j l, l ≠ r → l ≠ s → l ≠ t → X i l = X j l)
    (hrows : ∀ i k, |X i t k| ≤ 1)
    (hdegree : ∀ i, ∃ d : ℤ, ∀ k, ∑ l, X i l k = d)
    (hleft : ∀ i, ∃ c : ℤ, ∀ k, ∑ l, a i l * X i l k = c)
    (hright : ∀ i l, ∑ k, X i l k * z i k = 0)
    (hsum : ∀ i, ∑ k, z i k = 0)
    (hdist : ∀ i j, i ≠ j → ∃ l, ∑ k, X i l k * z j k ≠ 0)
    (hplane : ∃ (u v : J → ℝ) (x y : T → ℝ),
      ∀ i k, (z i k : ℝ) = u k * x i + v k * y i)
    (hgap : ∀ i, a i r ≠ a i s)
    (hdiv : ∀ i, Int.gcd (a i r - a i s) (a i r - a i t) ≤ G)
    (hsize : ∀ j k, |z j k| ≤ (H : ℤ) * |a j r - a j s|) :
    Fintype.card T ≤ 4 * (G * (Fintype.card J * H)) + 2 := by
  sorry

end FiniteMath.Verification.RegularTriples
