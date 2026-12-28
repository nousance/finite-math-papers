module

public import FiniteMath.LazyWalk.LazyParity

@[expose] public section

/-!
# A finite character average

For an atom of the fair sum we impose parity and one additional
finite quotient. The phase bound replaces the remaining phases by
lazy characteristics at doubled arguments. We only need the quotient
to detect zero among the finitely many doubled lazy sums.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical BigOperators

variable {I A H V E F R : Type} [Fintype I] [AddCommGroup A]
variable [AddCommGroup H] [Fintype H] [AddCommGroup V]

def bitCount (a : I → A) (s : A) : ℝ :=
  ∑ x : I → Bit, if bitSum a x = s then 1 else 0

def stepSum (a : I → A) (y : I → Step) : A := ∑ i, jump (y i) • a i

def returnMass (p : ℝ) (a : I → A) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) * (if stepSum a y = 0 then 1 else 0)

lemma return_nonneg {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (a : I → A) :
    0 ≤ returnMass p a :=
  sum_nonneg fun _ _ =>
    mul_nonneg (prod_nonneg fun _ _ => weight_nonneg hp hle _) (by split <;> norm_num)

omit [Fintype H] in
lemma char_sum (χ : AddChar H ℂ) (a : I → H) :
    χ (∑ i, a i) = ∏ i, χ (a i) := by
  suffices ∀ s : Finset I, χ (∑ i ∈ s, a i) = ∏ i ∈ s, χ (a i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- Fourier evaluation of a single lazy return on a finite quotient. -/
lemma expected_kernel (p : ℝ) (a : I → A) (π : A →+ H)
    (hπ : ∀ y, π ((2 : ℕ) • stepSum a y) = 0 ↔ stepSum a y = 0) :
    (𝔼 χ : AddChar H ℂ, ∏ i, kernel p (χ (π (a i)))) = returnMass p a := by
  have expand (χ : AddChar H ℂ) :
      ((∏ i, kernel p (χ (π (a i))) : ℝ) : ℂ) =
        ∑ y : I → Step, (↑(∏ i, weight p (y i)) : ℂ) * χ (π ((2 : ℕ) • stepSum a y)) := by
    rw [Complex.ofReal_prod]
    simp_rw [kernel_char]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro y _
    rw [prod_mul_distrib, Complex.ofReal_prod, stepSum, smul_sum, map_sum, char_sum]
    simp only [map_nsmul, map_zsmul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect, returnMass, Complex.ofReal_sum]
  simp_rw [expand]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_expect, AddChar.expect_apply_eq_ite, hπ]
  split <;> simp

/-- On the left a quotient may add collisions, which gives the required inequality. -/
lemma bitCount_le_expected_phase (a : I → A) (s : A) (par : A →+ V) (π : A →+ H) :
    bitCount a s ≤ (𝔼 χ : AddChar H ℂ, χ (-π s) *
      paritySum (fun i => par (a i)) (par s) (fun i => χ (π (a i)))).re := by
  simp_rw [paritySum, mul_sum]
  rw [expect_sum_comm, Complex.re_sum]
  apply sum_le_sum
  intro x _
  have he (χ : AddChar H ℂ) :
      χ (-π s) * phase (fun i => χ (π (a i))) x = χ (-π s + π (bitSum a x)) := by
    rw [AddChar.map_add_eq_mul, phase, bitSum, map_sum, char_sum]
    simp only [map_nsmul, AddChar.map_nsmul_eq_pow]
  have hb : bitSum (fun i => par (a i)) x = par (bitSum a x) := by
    simp only [bitSum, map_sum, map_nsmul]
  by_cases hx : bitSum a x = s
  · simp only [hb, hx, ite_true, he, neg_add_cancel, AddChar.map_zero_eq_one,
      Fintype.expect_const, Complex.one_re, le_refl]
  · rw [ite_eq_right hx]
    by_cases hp : par (bitSum a x) = par s
    · simp only [hb, ite_eq_left hp, he, AddChar.expect_apply_eq_ite]
      split <;> simp
    · simp [hb, hp]

variable [Fintype E] [Fintype F] [Fintype R] [Module Bit V]

/-- Two successive bases remove the fair-bit cost of the first block.
The lazy return on the right uses only columns in the third block. -/
theorem quotient_bound {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (a : I → A) (s : A) (par : A →+ V) (π : A →+ H)
    (e : E ⊕ F ⊕ R ≃ I)
    (hE : LinearIndependent Bit (left e (par ∘ a))) (d : R → F → Bit)
    (hd : ∀ i, bitSum (middle e (par ∘ a)) (d i) = right e (par ∘ a) i)
    (hπ : ∀ y, π ((2 : ℕ) • stepSum (right e a) y) = 0 ↔ stepSum (right e a) y = 0) :
    bitCount a s ≤ (Fintype.card (F → Bit) : ℝ) *
       ((Fintype.card (R → Bit) : ℝ) * returnMass p (right e a)) := by
  refine (bitCount_le_expected_phase a s par π).trans ?_
  rw [Complex.re_expect, ← expected_kernel p _ π hπ, mul_expect, mul_expect]
  apply expect_le_expect
  intro χ _
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, χ.norm_apply, one_mul]
  exact parity_bound hp hle e (par ∘ a) hE d hd (par s)
    (z := fun i => χ (π (a i))) (fun _ => χ.norm_apply _)

end LazyWalk
