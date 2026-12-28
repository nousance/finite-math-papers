module

public import FiniteMath.Shift.Shift
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Sharpness of the universal lazy-shift cutoff

For the single row of powers of two, zero requires all steps to vanish.
To reach one, the lowest digit either contributes +1 and leaves zero for
the higher digits, or contributes −1 and leaves one after division by two.
These recurrences decide the universal threshold exactly.
-/

noncomputable section
namespace LazyWalk
open Finset
open scoped Classical

/-- A single rational row with columns 1, 2, 4 and so on. -/
def binaryRow (n : ℕ) : Matrix Unit (Fin n) ℚ :=
  Matrix.of fun _ i => 2 ^ i.val

namespace BinaryRow

def value {n : ℕ} (x : Fin n → Step) : ℤ :=
  ∑ i, 2 ^ i.val * jump (x i)

def mass (p : ℝ) (n : ℕ) (z : ℤ) : ℝ :=
  ∑ x : Fin n → Step, (∏ i, weight p (x i)) *
    (if value x = z then 1 else 0)

lemma matrix_mass (p : ℝ) (n : ℕ) (z : ℤ) :
    (∑ x : Fin n → Step, (∏ i, weight p (x i)) *
      (if (binaryRow n).mulVec (fun i => (jump (x i) : ℚ)) =
        (fun _ => (z : ℚ)) then 1 else 0)) = mass p n z := by
  apply sum_congr rfl
  intro x _
  have he : (binaryRow n).mulVec (fun i => (jump (x i) : ℚ)) =
      (fun _ => (z : ℚ)) ↔ value x = z := by
    have hv (u : Unit) :
        (binaryRow n).mulVec (fun i => (jump (x i) : ℚ)) u = (value x : ℚ) := by
      simp [value, binaryRow, Matrix.mulVec, dotProduct]
    constructor
    · intro h
      exact Int.cast_injective (α := ℚ) ((hv ()).symm.trans (congrFun h ()))
    · intro h
      funext u
      rw [hv, h]
  simp only [he]

lemma zero_eq (p : ℝ) (n : ℕ) : lazyMass p (binaryRow n) = mass p n 0 := by
  have h := matrix_mass p n 0
  simp only [Int.cast_zero] at h
  unfold lazyMass
  convert! h using 2
  · congr 1
    exact Subsingleton.elim _ _
  · rw [show (fun _ : Unit => (0 : ℚ)) = (0 : Unit → ℚ) from rfl]
    split <;> rfl

private lemma value_cons {n : ℕ} (a : Step) (x : Fin n → Step) :
    value (Fin.cons a x) = jump a + 2 * value x := by
  unfold value
  rw [Fin.sum_univ_succ, mul_sum]
  simp [pow_succ', mul_assoc]

private lemma mass_succ (p : ℝ) (n : ℕ) (z : ℤ) :
    mass p (n+1) z = ∑ x : Fin n → Step, (∏ i, weight p (x i)) *
      ∑ a : Step, weight p a * (if jump a + 2 * value x = z then 1 else 0) := by
  unfold mass
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Step)).sum_comp, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  simp [Fin.prod_univ_succ, value_cons, mul_comm, mul_left_comm]

private lemma sum_bits' (f : Bit → ℝ) : ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma low_zero (p : ℝ) (t : ℤ) :
    (∑ a : Step, weight p a * (if jump a + 2*t = 0 then 1 else 0)) =
      (1 - 2*p) * (if t = 0 then 1 else 0) := by
  have hn : sign 0 + 2*t ≠ 0 := by rw [show sign 0 = -1 by decide]; omega
  have hp : sign 1 + 2*t ≠ 0 := by rw [show sign 1 = 1 by decide]; omega
  simp only [Step, Fintype.sum_option, sum_bits', weight, jump]
  simp [hn, hp]

private lemma low_one (p : ℝ) (t : ℤ) :
    (∑ a : Step, weight p a * (if jump a + 2*t = 1 then 1 else 0)) =
      p * ((if t = 0 then 1 else 0) + (if t = 1 then 1 else 0)) := by
  have hz : 2*t ≠ 1 := by omega
  have hn : sign 0 + 2*t = 1 ↔ t = 1 := by rw [show sign 0 = -1 by decide]; omega
  have hp : sign 1 + 2*t = 1 ↔ t = 0 := by rw [show sign 1 = 1 by decide]; omega
  simp only [Step, Fintype.sum_option, sum_bits', weight, jump, zero_add, ite_eq_right hz,
    hn, hp, mul_zero]
  ring

theorem zero_succ (p : ℝ) (n : ℕ) : mass p (n+1) 0 = (1-2*p) * mass p n 0 := by
  rw [mass_succ, mass, mul_sum]
  exact sum_congr rfl fun x _ => by rw [low_zero, mul_left_comm]

theorem one_succ (p : ℝ) (n : ℕ) :
    mass p (n+1) 1 = p * (mass p n 0 + mass p n 1) := by
  rw [mass_succ, mass, mass, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun x _ => by rw [low_one, mul_left_comm, mul_add]

theorem zero_mass (p : ℝ) (n : ℕ) : mass p n 0 = (1-2*p)^n := by
  induction n with
  | zero => simp [mass, value]
  | succ n ih => rw [zero_succ, ih, pow_succ']

/-- Above one quarter the mass at one exceeds the zero mass for some length.
For p at least one half, one column already suffices. -/
theorem exists_larger {p : ℝ} (hp : 1/4 < p) :
    ∃ n : ℕ, 0 < n ∧ mass p n 0 < mass p n 1 := by
  have hp0 : 0 < p := by linarith
  by_cases hhalf : p < 1/2
  · have hz : 0 < 1 - 2*p := by linarith
    have hpos (n : ℕ) : 0 < mass p n 0 := (zero_mass p n).symm ▸ pow_pos hz n
    let c := min p (4*p-1)
    have hc : 0 < c := lt_min hp0 (by linarith)
    by_contra! h
    have hbound (n : ℕ) : mass p n 1 ≤ mass p n 0 := by
      by_cases hn : 0 < n
      · exact h n hn
      · rw [show n = 0 by omega]
        simp [mass, value]
    have lower (n : ℕ) : (n:ℝ) * c * mass p n 0 ≤ mass p n 1 := by
      induction n with
      | zero => simp [mass, value]
      | succ n ih =>
        have hn : 0 ≤ mass p n 1 :=
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hc.le) (hpos n).le).trans ih
        have step : (1-2*p) * mass p n 1 + c * mass p n 0 ≤
            p * (mass p n 0 + mass p n 1) := by
          rcases le_total 1 (3*p) with hl | hl
          · linarith only [mul_le_mul_of_nonneg_right hl hn,
              mul_le_mul_of_nonneg_right (show c ≤ p from min_le_left _ _) (hpos n).le]
          · linarith only [mul_le_mul_of_nonneg_left (hbound n) (sub_nonneg.mpr hl),
              mul_le_mul_of_nonneg_right (show c ≤ 4*p-1 from min_le_right _ _) (hpos n).le]
        rw [Nat.cast_succ, one_succ, zero_succ]
        linarith only [step, mul_le_mul_of_nonneg_left ih hz.le,
          mul_nonneg (mul_nonneg hp0.le hc.le) (hpos n).le]
    obtain ⟨n, hn⟩ := exists_nat_gt (1/c)
    have hab := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hn) (hpos n)
    rw [one_mul] at hab
    exact (hab.trans_le (lower n)).not_ge (hbound n)
  · refine ⟨1, by decide, ?_⟩
    rw [zero_mass, one_succ p 0]
    simp [mass, value]
    linarith

end BinaryRow

/-- Explicit single-row counterexamples for every p strictly above 1/4. -/
theorem lazy_shift_fails {p : ℝ} (hp : 1/4 < p) :
    ∃ n : ℕ, 0 < n ∧ lazyMass p (binaryRow n) <
      ∑ y : Fin n → Step, (∏ i, weight p (y i)) *
       (if (binaryRow n).mulVec (fun i => (jump (y i) : ℚ)) =
         (fun _ => (1 : ℚ)) then 1 else 0) := by
  obtain ⟨n, hn, h⟩ := BinaryRow.exists_larger hp
  refine ⟨n, hn, ?_⟩
  rw [BinaryRow.zero_eq]
  simpa using h.trans_eq (BinaryRow.matrix_mass p n 1).symm

/-- The origin maximizes every lazy linear image precisely up to one quarter. -/
theorem lazy_shift_iff (p : ℝ) :
    (∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ),
      (∑ y : I → Step, (∏ i, weight p (y i)) *
        (if A.mulVec (fun i => (jump (y i) : ℚ)) = b then 1 else 0)) ≤ lazyMass p A) ↔
      p ≤ 1/4 := by
  constructor
  · intro h
    by_contra! hp
    obtain ⟨n, _, hn⟩ := lazy_shift_fails hp
    apply hn.not_ge
    convert! h (binaryRow n) (fun _ => 1) using 3
  · intro h _ _ _ _ A b
    exact lazy_shift_quarter h A b

end LazyWalk
