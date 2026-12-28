module

public import Review.ExpansionProof.BiasLaw

@[expose] public section

/-! # Sign reversal and bounds independent of the ambient dimension -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Bias

open Finset Core
open scoped Classical

variable {m : ℕ}

private def rev : Fin 3 → Fin 3 := ![0, 2, 1]

private theorem rev_rev (a : Fin 3) : rev (rev a) = a := by fin_cases a <;> rfl
private theorem base_rev (a : Fin 3) : base (rev a) = base a := by fin_cases a <;> rfl
private theorem shift_rev (a : Fin 3) : shift (rev a) = shift a := by fin_cases a <;> rfl

private theorem tilt_rev (a : Fin 3) : tilt (rev a) = -tilt a := by
  fin_cases a <;> norm_num [rev, tilt]

private def reversal : Equiv.Perm (Word m) :=
  Function.Involutive.toPerm (fun x i => rev (x i)) (fun x => funext fun i => rev_rev (x i))

private theorem wordVec_reversal (x : Word m) : wordVec (reversal x) = -wordVec x := by
  ext i
  change (letter (rev (x i)) : ℝ) = -(letter (x i) : ℝ)
  generalize x i = a
  fin_cases a <;> norm_num [rev, letter]

private theorem term_reversal (Z D : Finset (Fin m)) (x : Word m) :
    term Z D (reversal x) = (-1)^D.card * term Z D x := by
  have hr (i : Fin m) : reversal x i = rev (x i) := rfl
  simp only [term, hr, base_rev, shift_rev, tilt_rev, prod_neg]
  ring

/-- Reversing all signs simultaneously preserves the acceptance test. -/
theorem coeff_odd (V : Space m) (Z D : Finset (Fin m)) (ho : Odd D.card) :
    coeff V Z D = 0 := by
  have h := Equiv.sum_comp reversal (fun x => term Z D x * indicator V x)
  have hi (x : Word m) : indicator V (reversal x) = indicator V x := by
    simp [indicator, wordVec_reversal]
  simp only [term_reversal, hi, ho.neg_one_pow, one_mul, neg_mul, sum_neg_distrib] at h
  unfold coeff
  linarith

private def entry (Z D : Finset (Fin m)) (i : Fin m) : Fin 3 → ℝ :=
  if i ∈ Z then shift else if i ∈ D then tilt else base

private theorem term_eq_prod {Z D : Finset (Fin m)} (h : Disjoint Z D) (x : Word m) :
    term Z D x = ∏ i, entry Z D i (x i) := by
  rw [← prod_mul_prod_compl (Z ∪ D), prod_union h, term]
  congr 1
  · congr 1
    · exact prod_congr rfl fun i hi => by simp [entry, hi]
    · exact prod_congr rfl fun i hi => by
        simp [entry, hi, disjoint_right.mp h hi]
  · exact prod_congr rfl fun i hi => by
      simp only [mem_compl, mem_union, not_or] at hi
      simp [entry, hi.1, hi.2]

private theorem sum_abs_entry (Z D : Finset (Fin m)) (i : Fin m) :
    ∑ a, |entry Z D i a| = if i ∈ Z ∪ D then 2 else 1 := by
  by_cases hz : i ∈ Z <;> by_cases hd : i ∈ D <;>
    norm_num [entry, hz, hd, base, shift, tilt, Fin.sum_univ_three]

/-- Each corrected coordinate contributes total variation norm two.
All other coordinates contribute one. -/
theorem coeff_bound (V : Space m) {Z D : Finset (Fin m)} (h : Disjoint Z D) :
    |coeff V Z D| ≤ 2^(Z ∪ D).card := by
  unfold coeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Word m, ∏ i, |entry Z D i (x i)| := by
      apply sum_le_sum
      intro x _
      rw [← abs_prod, ← term_eq_prod h]
      by_cases hv : wordVec x ∈ V <;> simp [indicator, hv]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ => Fin 3) (fun i a => |entry Z D i a|)]
      simp only [sum_abs_entry, prod_ite_mem, univ_inter, prod_const]

end FiniteMath.Boundary.Expansion.Bias
end
