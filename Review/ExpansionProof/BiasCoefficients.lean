module

public import Review.ExpansionProof.BiasLaw

@[expose] public section

/-! # Identifying the constant, first-order zero and quadratic bias terms -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Bias

open Finset Core Tikhomirov
open scoped Classical

variable {m : ℕ}

theorem wordVec_asWord (y : Fin m → Bool) : wordVec (asWord y) = signs y :=
  asWord_value y

theorem wordVec_set_zero (x : Word m) (i : Fin m) :
    wordVec (Function.update x i 0) = Function.update (wordVec x) i 0 := by
  funext j
  by_cases h : j = i
  · subst j
    norm_num [wordVec, vector, letter]
  · simp [wordVec, vector, h]

private theorem term_no_zero (D : Finset (Fin m)) (x : Word m) :
    term ∅ D x = (∏ i ∈ D, 2 * wordVec x i) * colMass 0 (1 / 2) (1 / 2) x := by
  have he (i : Fin m) : tilt (x i) = (2 * wordVec x i) * base (x i) := by
    unfold wordVec vector
    generalize x i = a
    fin_cases a <;> norm_num [tilt, base, letter]
  simp only [term, empty_union, prod_empty, one_mul, he, prod_mul_distrib, mul_assoc]
  rw [prod_mul_prod_compl]
  rfl

/-- With no zero correction, the coefficients are unnormalized moments of
the accepted fair signs. -/
theorem coeff_no_zero (V : Space m) (D : Finset (Fin m)) :
    coeff V ∅ D = (∑ y ∈ accepted V, ∏ i ∈ D, 2 * signs y i) / 2^m := by
  let F := fun x : Word m => if wordVec x ∈ V then ∏ i ∈ D, 2 * wordVec x i else 0
  calc
    _ = ∑ x, F x * colMass 0 (1 / 2) (1 / 2) x := by
      apply sum_congr rfl
      intro x _
      by_cases h : wordVec x ∈ V <;> simp [F, indicator, h, term_no_zero]
    _ = _ := by
      rw [sum_word_fair, accepted, sum_filter]
      simp only [F, wordVec_asWord]

@[simp] theorem coeff_base (V : Space m) : coeff V ∅ ∅ = fair V := by
  simp [coeff_no_zero, fair]

theorem coeff_pair (V : Space m) {i j : Fin m} (h : i ≠ j) :
    coeff V ∅ {i, j} = 4 * (∑ y ∈ accepted V, signs y i * signs y j) / 2^m := by
  rw [coeff_no_zero, mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [prod_insert (by simpa using h), prod_singleton]
  ring

private def forcedLaw : Fin 3 → ℝ := ![1, 0, 0]

private theorem term_one_zero (i : Fin m) (x : Word m) :
    term {i} ∅ x = piW (Function.update (fun _ => base) i forcedLaw) x -
      colMass 0 (1 / 2) (1 / 2) x := by
  have hd : shift (x i) = forcedLaw (x i) - base (x i) := by
    generalize x i = a
    fin_cases a <;> norm_num [base, shift, forcedLaw]
  change _ = _ - ∏ j, base (x j)
  rw [term, piW, ← prod_mul_prod_compl {i}, ← prod_mul_prod_compl {i} (fun j => base (x j))]
  have h : (∏ j ∈ ({i} : Finset (Fin m))ᶜ,
      Function.update (fun _ => base) i forcedLaw j (x j)) =
      ∏ j ∈ ({i} : Finset (Fin m))ᶜ, base (x j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i by simpa using hj)]
  simp only [h, prod_singleton, prod_empty, mul_one, union_empty, hd, Function.update_self,
    sub_mul]

private theorem forced_expectation (V : Space m) (i : Fin m) :
    (∑ x, piW (Function.update (fun _ => base) i forcedLaw) x * indicator V x) =
      zeroFair V i := by
  rw [replace_law (fun _ => base) i base_sum]
  have h (x : Word m) :
      (∑ a, forcedLaw a * indicator V (Function.update x i a)) =
      indicator V (Function.update x i 0) := by
    simp [forcedLaw, Fin.sum_univ_three]
  simp_rw [h]
  have hsum := sum_word_fair (m := m) (fun x => indicator V (Function.update x i 0))
  simp only [indicator, wordVec_set_zero, wordVec_asWord, sum_boole] at hsum
  simp only [mul_comm (piW _ _), indicator, wordVec_set_zero]
  exact hsum

/-- The linear coefficient of ρ at a label is the gain from forcing
that label to zero minus the ordinary fair probability. -/
theorem coeff_one_zero (V : Space m) (i : Fin m) :
    coeff V {i} ∅ = zeroFair V i - fair V := by
  simp_rw [coeff, term_one_zero, sub_mul, sum_sub_distrib]
  rw [forced_expectation]
  congr 1
  simp only [indicator, mul_ite, mul_one, mul_zero]
  exact column_fair V

end FiniteMath.Boundary.Expansion.Bias
end
