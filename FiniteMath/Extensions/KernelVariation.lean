module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A deterministic estimate in the adjacent-loss argument of Kernels of
random weighted graphs. A distribution whose quadratic cost is close
to the infimum has nearly constant mean cost at its sampled vertices.
All sums here are finite. The lower bound need not be attained.
-/

namespace KernelVariation

open Finset

noncomputable section

variable {I : Type*} [Fintype I]

def price (C : I → I → ℝ) (p : I → ℝ) (i : I) : ℝ :=
  ∑ j, p j * C i j

def energy (C : I → I → ℝ) (p : I → ℝ) : ℝ :=
  ∑ i, p i * price C p i

def spread (C : I → I → ℝ) (p : I → ℝ) : ℝ :=
  ∑ i, p i * |price C p i - energy C p|

/-- Use a centred sign as a bounded, mean-zero perturbation. -/
theorem direction (p v : I → ℝ) (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) :
    ∃ f : I → ℝ, (∀ i, -1 ≤ f i ∧ f i ≤ 1) ∧
      ∑ i, p i * f i = 0 ∧
      2 * (∑ i, p i * f i * v i) = ∑ i, p i * |v i - ∑ j, p j * v j| := by
  let a := ∑ j, p j * v j
  let h (i : I) : ℝ := if a ≤ v i then 1 else -1
  let b := ∑ i, p i * h i
  have h1 (i : I) : -1 ≤ h i ∧ h i ≤ 1 := by
    unfold h
    split <;> constructor <;> linarith
  have lo : -1 ≤ b := by
    calc
      _ = ∑ i, p i * (-1) := by rw [← sum_mul, mass, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i).1 (pos i)
  have hi : b ≤ 1 := by
    calc
      _ ≤ ∑ i, p i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i).2 (pos i)
      _ = _ := by simp [mass]
  let f (i : I) := (h i - b) / 2
  refine ⟨f, fun i => ?_, ?_, ?_⟩
  · unfold f
    constructor <;> linarith [(h1 i).1, (h1 i).2]
  · have term (i : I) : p i * f i = (p i * h i - p i * b) / 2 := by
      unfold f
      ring
    simp_rw [term, div_eq_mul_inv]
    rw [← sum_mul, sum_sub_distrib, ← sum_mul, mass, one_mul]
    change (b-b)*(2:ℝ)⁻¹ = 0
    ring
  · have term (i : I) :
        2 * (p i * f i * v i) =
          p i * |v i - a| + a * (p i * h i) - b * (p i * v i) := by
      have sgn : |v i - a| = h i * (v i - a) := by
        unfold h
        split
        · next hpos => rw [abs_of_nonneg (sub_nonneg.mpr hpos), one_mul]
        · next hneg =>
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hneg))]
          ring
      rw [sgn]
      unfold f
      ring
    rw [mul_sum]
    simp_rw [term]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    change (∑ i, p i * |v i - a|) + a * b - b * a = _
    rw [mul_comm a b, add_sub_cancel_right]

theorem expand (C : I → I → ℝ) (symm : ∀ i j, C i j = C j i) (p f : I → ℝ) (t : ℝ) :
    energy C (fun i => p i * (1 - t*f i)) =
    energy C p - t * (2 * ∑ i, p i * f i * price C p i) +
      t^2 * energy C (fun i => p i * f i) := by
  let y (i j : I) := p i * f i * (p j * C i j)
  have eq (i j : I) :
      p i * (1 - t*f i) * (p j * (1 - t*f j) * C i j) =
      p i * (p j * C i j) - t * y i j - t * y j i +
      t^2 * (p i * f i * (p j * f j * C i j)) := by
    unfold y
    rw [symm j i]
    ring
  have swap : (∑ i, ∑ j, y j i) = ∑ i, ∑ j, y i j := sum_comm
  unfold energy price
  simp only [mul_sum, eq, sum_add_distrib, sum_sub_distrib]
  simp only [← mul_sum, swap]
  unfold y
  simp only [← mul_sum]
  ring

theorem remainder (C : I → I → ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (p f : I → ℝ) (pos : ∀ i, 0 ≤ p i) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) :
    energy C (fun i => p i * f i) ≤ energy C p := by
  unfold energy price
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have cross : f i * f j ≤ 1 := by
    have h₁ : 0 ≤ (1 - f i) * (1 + f j) :=
      mul_nonneg (by linarith [(hf i).2]) (by linarith [(hf j).1])
    have h₂ : 0 ≤ (1 + f i) * (1 - f j) :=
      mul_nonneg (by linarith [(hf i).1]) (by linarith [(hf j).2])
    linarith
  calc
    _ = p i * (p j * C i j) * (f i * f j) := by ring
    _ ≤ p i * (p j * C i j) * 1 :=
      mul_le_mul_of_nonneg_left cross (mul_nonneg (pos i) (mul_nonneg (pos j) (hC i j)))
    _ = _ := mul_one _

/-- The error in the mean price is bounded by the energy gap divided by
the step size plus the second order term. This form allows step zero. -/
theorem variation (C : I → I → ℝ) (hC : ∀ i j, 0 ≤ C i j) (symm : ∀ i j, C i j = C j i)
    (p : I → ℝ) (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (L : ℝ) (bound : ∀ q : I → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → L ≤ energy C q)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * spread C p ≤ energy C p - L + t^2 * energy C p := by
  obtain ⟨f, hf, hf0, hdir⟩ := direction p (price C p) pos mass
  let q (i : I) := p i * (1 - t * f i)
  have qpos (i : I) : 0 ≤ q i := by
    have h := mul_le_mul_of_nonneg_left (hf i).2 ht
    exact mul_nonneg (pos i) (by linarith)
  have qmass : ∑ i, q i = 1 := by
    have point (i : I) : q i = p i - t * (p i * f i) := by unfold q; ring
    simp_rw [point]
    rw [sum_sub_distrib, ← mul_sum, hf0, mass, mul_zero, sub_zero]
  change 2 * (∑ i, p i * f i * price C p i) = spread C p at hdir
  have lower := bound q qpos qmass
  unfold q at lower
  rw [expand C symm p f t, hdir] at lower
  linarith only [lower, mul_le_mul_of_nonneg_left (remainder C hC p f pos hf) (sq_nonneg t)]

end

end KernelVariation
