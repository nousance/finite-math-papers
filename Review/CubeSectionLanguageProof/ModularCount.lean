module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Proposition 11.9: the equation `x₁ + ⋯ + x_m ≡ 0` modulo three

The numbers `c_r(m)` of the `x ∈ {0,1}^m` with sum `r` modulo three satisfy
`c_r(m+1) = c_r(m) + c_(r-1)(m)`. Six steps give `c_0(m+6) = c_0(m) + 21 · 2^m`, so
`3 c_0(m) + 2 = 2^m` for `m ≡ 3` modulo six. (The paper uses third roots of unity.) The binary digits of
`(2^(2h+1) - 2)/3` are `h` pairs `01` from the least digit on, then nothing. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionExamples.Modular

open Finset
open scoped Classical

/-- The number of `x ∈ {0,1}^m` with sum `r` modulo three. -/
def residue (m : ℕ) (r : ZMod 3) : ℕ :=
  #(univ.filter fun x : Fin m → ZMod 2 => ∑ i, ((x i).val : ZMod 3) = r)

theorem residue_zero (r : ZMod 3) : residue 0 r = if r = 0 then 1 else 0 := by
  unfold residue
  simp only [univ_eq_empty, sum_empty]
  split_ifs with h
  · subst h
    simp
  · rw [filter_false_of_mem fun _ _ h' => h h'.symm, card_empty]

theorem residue_succ (m : ℕ) (r : ZMod 3) : residue (m+1) r = residue m r + residue m (r - 1) := by
  unfold residue
  simp only [card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m+1) => ZMod 2), Fintype.sum_prod_type]
  have h2 : ∀ g : ZMod 2 → ℕ, ∑ a, g a = g 0 + g 1 := fun g => Fin.sum_univ_two g
  rw [h2]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    simp [Fin.consEquiv, Fin.sum_univ_succ]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    have h1 : ((1 : ZMod 2).val : ZMod 3) = 1 := by decide
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h1]
    rw [eq_iff_iff, eq_sub_iff_add_eq, add_comm]

/-- The three numbers at `m = 6n + 3`. -/
theorem residue_values (n : ℕ) : 3 * residue (6*n+3) 0 + 2 = 2^(6*n+3) ∧
    3 * residue (6*n+3) 1 = 2^(6*n+3) + 1 ∧ 3 * residue (6*n+3) 2 = 2^(6*n+3) + 1 := by
  have e0 : (0 : ZMod 3) - 1 = 2 := by decide
  have e1 : (1 : ZMod 3) - 1 = 0 := by decide
  have e2 : (2 : ZMod 3) - 1 = 1 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  induction n with
  | zero => simp [residue_succ, residue_zero, e0, e2, h20, h10]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hs : 6 * (n+1) + 3 = 6*n+3+1+1+1+1+1+1 := by ring
    rw [hs]
    generalize 6*n+3 = m at *
    simp only [residue_succ, e0, e1, e2]
    simp only [pow_succ]
    generalize 2^m = q at *
    omega

theorem equation_count {m : ℕ} (hm : m % 6 = 3) :
    #(univ.filter fun x : Fin m → ZMod 2 => ∑ i, ((x i).val : ZMod 3) = 0) = (2^m - 2) / 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 6*n+3 := ⟨m/6, by omega⟩
  have h : 3 * #(univ.filter fun x : Fin (6*n+3) → ZMod 2 => ∑ i, ((x i).val : ZMod 3) = 0) + 2 =
    2^(6*n+3) := (residue_values n).1
  omega

/-- `(2^(2h+1) - 2)/3` has `h` binary ones. -/
theorem digits_count (h : ℕ) : (Nat.digits 2 ((2^(2*h+1) - 2) / 3)).count 1 = h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h3 : ∀ j : ℕ, 2^(2*j+1) % 3 = 2 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [show 2*(j+1)+1 = 2*j+1+1+1 by ring, pow_succ, pow_succ]
        omega
    have hge : 2 ≤ 2^(2*h+1) := by
      calc 2 = 2^1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstep : (2^(2*(h+1)+1) - 2) / 3 = 2 * (1 + 2 * ((2^(2*h+1) - 2) / 3)) := by
      have h4 := h3 h
      rw [show 2*(h+1)+1 = 2*h+1+1+1 by ring, pow_succ, pow_succ]
      omega
    rw [hstep, Nat.digits_def' (by norm_num) (by omega), Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by norm_num), Nat.digits_def' (by norm_num) (by omega),
      show (1 + 2 * ((2^(2*h+1) - 2) / 3)) % 2 = 1 by omega,
      show (1 + 2 * ((2^(2*h+1) - 2) / 3)) / 2 = (2^(2*h+1) - 2) / 3 by omega]
    simp [ih]

theorem equation_ones {m : ℕ} (hm : m % 6 = 3) :
    (Nat.digits 2 ((2^m - 2) / 3)).count 1 = (m - 1) / 2 := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2*h+1 := ⟨(m-1)/2, by omega⟩
  rw [digits_count]
  omega

/-- The densities increase. -/
theorem densities_strictMono :
    StrictMono fun n : ℕ => ((2:ℝ)^(6*n+3) - 2) / 3 / 2^(6*n+3) := by
  have h : ∀ n : ℕ, ((2:ℝ)^(6*n+3) - 2) / 3 / 2^(6*n+3) = 1/3 - 2/3 * (1/2^(6*n+3)) := by
    intro n
    field_simp
  intro a b hab
  simp only [h]
  have : (1:ℝ)/2^(6*b+3) < 1/2^(6*a+3) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  linarith

end FiniteMath.Verification.CubeSectionExamples.Modular
