module

public import Review.ExpansionProof.LinkSmallSystems

@[expose] public section

/-!
# Exact defect-two copy terms

No restrictions on the real weights or the column count are needed.
For a signed triple the three nonconstant orientations have equal mass.
For each perfect matching the two pair laws multiply independently.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Expansion
open scoped Classical

namespace Small

private def oneWord : Fin 3 ≃ Word 1 where
  toFun z _ := z
  invFun y := y 0
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i; rfl

private def twoWord : Fin 3 × Fin 3 ≃ Word 2 where
  toFun z := ![z.1, z.2]
  invFun y := (y 0, y 1)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem actual_triple (r p b : ℝ) (o : Bool × Bool) :
    actual r p b (triple o).space =
      if o.1 && o.2 then r^3+p^3+b^3 else r^3+p*b*(p+b) := by
  rw [actual_copy, ← oneWord.sum_comp, Fin.sum_univ_three]
  rcases o with ⟨s, t⟩
  cases s <;> cases t <;>
    norm_num [triple, colMass, Fin.prod_univ_three, duplicateWord, orientLetter, oneWord] <;> ring

def pairMass (r p b : ℝ) (o : Bool) : ℝ :=
  ∑ z : Fin 3, ![r,p,b] z * ![r,p,b] (orientLetter o z)

theorem pairMass_eq (r p b : ℝ) (o : Bool) :
    pairMass r p b o = if o then r^2+p^2+b^2 else r^2+2*p*b := by
  cases o <;> norm_num [pairMass, orientLetter, Fin.sum_univ_three] <;> ring

theorem actual_twoPairs (r p b : ℝ) (j : Fin 3) (s t : Bool) :
    actual r p b (twoPairs (j,s,t)).space = pairMass r p b s * pairMass r p b t := by
  rw [actual_copy, ← twoWord.sum_comp, Fintype.sum_prod_type, pairMass, pairMass, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  let μ := ![r,p,b]
  let u := μ (orientLetter s x)
  let v := μ (orientLetter t y)
  rw [colMass, Fin.prod_univ_four]
  fin_cases j
  · change μ x * u * μ y * v = μ x * u * (μ y * v)
    ring
  · change μ x * μ y * u * v = μ x * u * (μ y * v)
    ring
  · change μ x * μ y * v * u = μ x * u * (μ y * v)
    ring

end Small

theorem small_three (r p b : ℝ) (n : ℕ) :
    (∑ V ∈ Partition.fullFamily 3 2, (actual r p b V)^n) =
      (r^3+p^3+b^3)^n + 3*(r^3+p*b*(p+b))^n := by
  rw [Small.sum_three, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Small.actual_triple, Bool.and_self, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
  ring

theorem small_four (r p b : ℝ) (n : ℕ) :
    (∑ V ∈ Partition.fullFamily 4 2, (actual r p b V)^n) =
      3*((r^2+p^2+b^2)^n + (r^2+2*p*b)^n)^2 := by
  rw [Small.sum_four]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Small.actual_twoPairs, Small.pairMass_eq,
    Bool.false_eq_true, ite_true, ite_false, mul_pow, sum_const, card_fin, nsmul_eq_mul]
  push_cast
  ring

end FiniteMath.Boundary.Links
end
