module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Orthogonality on a group with characters valued in the residues modulo three.
The two real functions below avoid any choice of complex embedding. -/

namespace TernaryProduct

open Finset

noncomputable section

def ci (x : ZMod 3) : ℤ := if x = 0 then 2 else -1
def si (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

def cos3 (x : ZMod 3) : ℝ := ci x
def sin3 (x : ZMod 3) : ℝ := si x

theorem sin_neg_one : sin3 (-1) = -1 := by
  unfold sin3
  rw [show si (-1) = -1 by decide]
  norm_num

theorem sin_zero : sin3 0 = 0 := by simp [sin3, si]

theorem sin_one : sin3 1 = 1 := by simp [sin3, si]

theorem relate (x : ZMod 3) : cos3 x = 2 - 3 * (sin3 x)^2 := by
  have h : ci x = 2 - 3 * (si x)^2 := by fin_cases x <;> decide
  unfold cos3 sin3
  exact_mod_cast h

private theorem plus_law (x y : ZMod 3) :
    cos3 x * cos3 y = cos3 (x - y) + cos3 (x + y) := by
  have h : ci x * ci y = ci (x - y) + ci (x + y) := by fin_cases x <;> fin_cases y <;> decide
  unfold cos3
  exact_mod_cast h

private theorem minus_law (x y : ZMod 3) :
    3 * (sin3 x * sin3 y) = cos3 (x - y) - cos3 (x + y) := by
  have h : 3 * (si x * si y) = ci (x - y) - ci (x + y) := by
    fin_cases x <;> fin_cases y <;> decide
  unfold cos3 sin3
  exact_mod_cast h

private theorem step_law (x y : ZMod 3) (h : y ≠ 0) :
    cos3 x + cos3 (x + y) + cos3 (x - y) = 0 := by
  have hi : ci x + ci (x + y) + ci (x - y) = 0 := by
    fin_cases y
    · exact False.elim (h rfl)
    · fin_cases x <;> decide
    · fin_cases x <;> decide
  unfold cos3
  exact_mod_cast hi

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

theorem restrict_sum {f : I → V} (hf : Function.Injective f) (g : V → ℝ)
    (hg : ∀ x, 0 ≤ g x) : ∑ i, g (f i) ≤ ∑ x, g x := by
  let e : I ↪ V := ⟨f, hf⟩
  have h : (univ.map e) ⊆ univ := subset_univ _
  have le := sum_le_sum_of_subset_of_nonneg (f := g) h (fun i _ _ => hg i)
  rw [sum_map] at le
  exact le

/-- Schur's test on the absolute Gram row sums. -/
theorem frame (u : V → J → ℝ) (C : ℝ)
    (bound : ∀ i, ∑ j, |∑ v, u v i * u v j| ≤ C)
    (x : J → ℝ) : ∑ v, (u v ⬝ᵥ x)^2 ≤ C * (x ⬝ᵥ x) := by
  let g := fun i j => |∑ v, u v i * u v j|
  have sym (i j : J) : g i j = g j i := by simp only [g, mul_comm]
  have each (i j : J) :
      (∑ v, u v i * u v j) * (x i * x j) ≤
        g i j * (x i)^2 / 2 + g j i * (x j)^2 / 2 := by
    rw [sym j i]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_mul]
    change g i j * (|x i| * |x j|) ≤ _
    have hg : 0 ≤ g i j := abs_nonneg _
    have h := mul_nonneg hg (sq_nonneg (|x i| - |x j|))
    rw [sub_sq, sq_abs, sq_abs] at h
    linarith
  have half : (∑ i, ∑ j, g i j * (x i)^2 / 2) ≤ C * (x ⬝ᵥ x) / 2 := by
    simp only [dotProduct]
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bound i) (sq_nonneg _)) (by norm_num)
  calc
    _ = ∑ i, ∑ j, (∑ v, u v i * u v j) * (x i * x j) := by
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl ?_
      intro i _
      rw [Finset.sum_comm]
      refine sum_congr rfl ?_
      intro j _
      exact sum_congr rfl (fun v _ => by ring)
    _ ≤ ∑ i, ∑ j, (g i j * (x i)^2 / 2 + g j i * (x j)^2 / 2) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => each i j))
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => g j i * (x j)^2 / 2)]
      linarith only [half]

variable [AddCommGroup V]

open scoped Classical

private theorem orthog (f : V →+ ZMod 3) :
    ∑ x, cos3 (f x) = if f = 0 then 2 * (Fintype.card V : ℝ) else 0 := by
  by_cases h : f = 0
  · simp [h, cos3, ci, mul_comm]
  rw [ite_eq_right h]
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra he
    apply h
    ext x
    exact not_not.mp (fun hx => he ⟨x, hx⟩)
  have st : (∑ x, (cos3 (f x) + cos3 (f (x + y)) + cos3 (f (x + -y)))) = 0 := by
    apply sum_eq_zero
    intro x _
    simpa only [map_add, map_neg, sub_eq_add_neg] using step_law (f x) (f y) hy
  have shift (z : V) : (∑ x, cos3 (f x)) = ∑ x, cos3 (f (x + z)) :=
    (Fintype.sum_equiv (Equiv.addRight z) (fun x => cos3 (f (x + z)))
      (fun x => cos3 (f x)) (fun _ => rfl)).symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← shift y, ← shift (-y)] at st
  linarith

omit [Fintype V] in
private theorem indicator_sum (f : J → V →+ ZMod 3) (hf : Function.Injective f)
    (b : V →+ ZMod 3) (t : ℝ) (ht : 0 ≤ t) :
    (∑ j, if b = f j then t else 0) ≤ t := by
  by_cases hb : ∃ i, b = f i
  · obtain ⟨i, rfl⟩ := hb
    simp [hf.eq_iff]
  · rw [not_exists] at hb
    simp [hb, ht]

private theorem two_sums (f : J → V →+ ZMod 3) (hf : Function.Injective f) (i : J)
    (σ : ℝ) (hs : |σ| = 1) :
    (∑ j, |(∑ v, cos3 (f i v - f j v)) + σ * (∑ v, cos3 (f i v + f j v))|) ≤
      4 * Fintype.card V := by
  let D : ℝ := 2 * Fintype.card V
  have hD : 0 ≤ D := by unfold D; positivity
  have p (j : J) :
      |(∑ v, cos3 (f i v - f j v)) + σ * (∑ v, cos3 (f i v + f j v))| ≤
      (if f i = f j then D else 0) + (if -f i = f j then D else 0) := by
    change |(∑ v, cos3 ((f i - f j) v)) + σ * (∑ v, cos3 ((f i + f j) v))| ≤ _
    apply le_trans (abs_add_le _ _)
    rw [abs_mul σ, hs, one_mul, orthog, orthog, sub_eq_zero, ← neg_eq_iff_add_eq_zero]
    change |if f i = f j then D else 0| + |if -f i = f j then D else 0| ≤ _
    split_ifs <;> simp [abs_of_nonneg hD]
  apply le_trans (sum_le_sum (fun j _ => p j))
  rw [Finset.sum_add_distrib]
  apply (add_le_add (indicator_sum f hf (f i) D hD) (indicator_sum f hf (-f i) D hD)).trans
  unfold D
  linarith

/-- The doubled cosine part of the ternary character table. -/
theorem cos_test (f : J → V →+ ZMod 3) (hf : Function.Injective f) (x : J → ℝ) :
    (∑ v, ((fun j => cos3 (f j v)) ⬝ᵥ x)^2) ≤ 4 * Fintype.card V * (x ⬝ᵥ x) := by
  apply frame (fun v j => cos3 (f j v))
  intro i
  simp only [plus_law, Finset.sum_add_distrib]
  simpa only [one_mul] using two_sums f hf i 1 (by norm_num)

/-- The sign-valued part, with values 0, 1, -1. -/
theorem sin_test (f : J → V →+ ZMod 3) (hf : Function.Injective f) (x : J → ℝ) :
    (∑ v, ((fun j => sin3 (f j v)) ⬝ᵥ x)^2) ≤ 4 * Fintype.card V / 3 * (x ⬝ᵥ x) := by
  apply frame (fun v j => sin3 (f j v))
  intro i
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  rw [mul_comm, Finset.mul_sum]
  have term (j : J) :
      3 * |∑ v, sin3 (f i v) * sin3 (f j v)| =
      |(∑ v, cos3 (f i v - f j v)) + -1 * (∑ v, cos3 (f i v + f j v))| := by
    rw [show (3 : ℝ) = |(3 : ℝ)| from by norm_num, ← abs_mul, Finset.mul_sum]
    simp only [minus_law, Finset.sum_sub_distrib, neg_one_mul]
    rw [sub_eq_add_neg (∑ v, cos3 (f i v - f j v))]
  simp only [term]
  exact two_sums f hf i (-1) (by norm_num)

end
end TernaryProduct
