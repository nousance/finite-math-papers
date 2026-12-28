module

public import Review.MarginSquareProof.Glue
public import Review.MarginSquareProof.Circle
public import Review.MarginSquareProof.Criterion

@[expose] public section

/-! # The kernels of the joined square -/

noncomputable section
namespace MarginSquare
open Finset
open scoped Classical

/-- The null vector of the joined square on both sides: a factor -2 from one copy to the next. -/
def long {t : ℕ} (y : Fin t × Fin 14) : ℝ := (-2) ^ y.1.val * null y.2

lemma glue_ones {t : ℕ} {B : Fin 14 → Fin 14 → ℤ} {Q : Fin t → Fin t → ℤ} {P R P' R' : Fin 14 → ℤ} {q : ℤ}
    (hB : ∀ a, ∑ b, B a b = 6) (hQ : ∀ i, ∑ j, Q i j = q) (hP : ∑ b, P' b = 2) (hR : ∑ b, R' b = 2)
    (x : Fin t × Fin 14) : ∑ y, (glue B Q P R P' R' x y : ℝ) = 6 + 14 * q := by
  have h := glue_apply B Q P R P' R' (fun _ => 1) x.1 x.2
  have j0 : ∀ n, jump P' R' (fun _ : Fin t × Fin 14 => (1 : ℝ)) n = 0 := by
    intro n
    have e1 : ∑ b, (P' b : ℝ) = 2 := by exact_mod_cast hP
    have e2 : ∑ b, (R' b : ℝ) = 2 := by exact_mod_cast hR
    unfold jump ext
    simp only [mul_one, e1, e2]
    split_ifs <;> first | omega | norm_num
  have e3 : ∑ b, (B x.2 b : ℝ) = 6 := by exact_mod_cast hB x.2
  have e4 : ∑ j, (Q x.1 j : ℝ) = q := by exact_mod_cast hQ x.1
  simp only [mul_one, j0, mul_zero, ite_self, sub_zero, add_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_mul, e3, e4] at h
  rw [h]; push_cast; ring

lemma glue_long {t : ℕ} {B : Fin 14 → Fin 14 → ℤ} {Q : Fin t → Fin t → ℤ} {P R P' R' : Fin 14 → ℤ}
    (hB : ∀ a, ∑ b, B a b * null b = 0) (hP : ∑ b, null b * P' b = -2 * ∑ b, null b * R' b)
    (x : Fin t × Fin 14) : ∑ y, (glue B Q P R P' R' x y : ℝ) * long y = 0 := by
  have h := glue_apply B Q P R P' R' long x.1 x.2
  have pull : ∀ (F : Fin 14 → ℤ) (j : Fin t), ∑ b, (F b : ℝ) * long (j, b) =
      (-2) ^ j.val * ((∑ b, F b * null b : ℤ) : ℝ) := by
    intro F j
    push_cast; rw [mul_sum]
    apply sum_congr rfl; intro b _; unfold long; ring
  have j0 : ∀ n, jump P' R' (long : Fin t × Fin 14 → ℝ) n = 0 := by
    intro n
    unfold jump ext
    simp only [pull]
    have e : ((∑ b, P' b * null b : ℤ) : ℝ) = -2 * ((∑ b, R' b * null b : ℤ) : ℝ) := by
      have : ∑ b, P' b * null b = -2 * ∑ b, R' b * null b := by
        simpa only [mul_comm] using hP
      rw [this]; push_cast; ring
    split_ifs <;> first | omega | rfl | (rw [e, pow_succ]; ring)
  have S0 : ∀ j : Fin t, ∑ b, long (j, b) = 0 := by
    intro j
    have := pull (fun _ => 1) j
    simp only [Int.cast_one, one_mul, null_sum, Int.cast_zero, mul_zero] at this
    exact this
  simp only [j0, S0, pull, hB, Int.cast_zero, mul_zero, ite_self, sum_const_zero, sub_zero, add_zero] at h
  exact h

abbrev square (s : ℕ) : Fin (7 * s + 1) × Fin 14 → Fin (7 * s + 1) × Fin 14 → ℤ :=
  glue seed (circ s) rowOut rowIn colOut colIn

lemma square_bits (s : ℕ) (x y : Fin (7 * s + 1) × Fin 14) : square s x y = 0 ∨ square s x y = 1 := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  unfold square glue
  by_cases h : i = j
  · subst h
    have h1 : ¬ i.val = i.val + 1 := by omega
    have b := seed_bits a b (if i.val + 1 < 7 * s + 1 then 1 else 0) (if 0 < i.val then 1 else 0)
    simp only [h1, circ_diag, true_and, ite_true, ite_false, add_zero, sub_zero] at b ⊢
    split_ifs at b ⊢ <;> simpa using b
  · have c := cross_bits a b
    simp only [h, false_and, ite_false, add_zero, zero_add, zero_sub]
    by_cases h1 : j.val = i.val + 1
    · have h2 : ¬ i.val = j.val + 1 := by omega
      simp only [h2, ite_false, circ_next s h1]
      simp only [h1, ite_true]
      simpa using c.1
    by_cases h2 : i.val = j.val + 1
    · simp only [h1, ite_false, circ_prev s h2]
      simp only [h2, ite_true]
      simpa using c.2
    · simp only [h1, h2, ite_false]
      simpa using circ_bits s i j

lemma square_row (s : ℕ) (x : Fin (7 * s + 1) × Fin 14) : ∑ y, (square s x y : ℝ) = 6 * (7 * s + 1) := by
  rw [glue_ones seed_row (circ_row s) sum_colOut sum_colIn]; push_cast; ring

lemma square_col (s : ℕ) (y : Fin (7 * s + 1) × Fin 14) : ∑ x, (square s x y : ℝ) = 6 * (7 * s + 1) := by
  simp only [square, glue_swap seed]
  rw [glue_ones seed_col (circ_col s) sum_rowOut sum_rowIn]; push_cast; ring

lemma square_left (s : ℕ) (y : Fin (7 * s + 1) × Fin 14) : ∑ x, long x * (square s x y : ℝ) = 0 := by
  simp only [square, glue_swap seed, mul_comm (long _)]
  apply glue_long
  · intro a; simpa only [mul_comm] using null_seed a
  · rw [null_rowOut, null_rowIn]; norm_num

lemma square_right (s : ℕ) (x : Fin (7 * s + 1) × Fin 14) : ∑ y, (square s x y : ℝ) * long y = 0 := by
  apply glue_long seed_null
  rw [null_colOut, null_colIn]; norm_num

lemma square_kernel (s : ℕ) (z : Fin (7 * s + 1) × Fin 14 → ℝ)
    (h : ∀ x, ∑ y, (square s x y : ℝ) * z y = 0) : ∃ c, ∀ y, z y = c * long y := by
  have w := fun i => glue_weighted seed (circ s) rowOut rowIn colOut colIn z i null
  have h' : ∀ i a, ∑ y, (glue seed (circ s) rowOut rowIn colOut colIn (i, a) y : ℝ) * z y = 0 := fun i a => h (i, a)
  simp only [h', mul_zero, sum_const_zero, null_seed, null_sum, null_rowOut, null_rowIn, Int.cast_zero,
    zero_mul, add_zero, zero_sub] at w
  have J : ∀ n, n < 7 * s + 1 → jump colOut colIn z n = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have := w ⟨0, hn⟩
      simp only [lt_irrefl, ite_false, mul_zero, add_zero] at this
      push_cast at this; linarith
    | succ n ih =>
      intro hn
      have := w ⟨n + 1, hn⟩
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel, ih (by omega), mul_zero, add_zero] at this
      push_cast at this; linarith
  have J' : ∀ i : Fin (7 * s + 1), (if 0 < i.val then jump colOut colIn z (i.val - 1) else 0) = 0 := by
    intro i; split_ifs
    · exact J _ (by omega)
    · rfl
  have S0 : (fun j => ∑ b, z (j, b)) = 0 := by
    apply circ_kernel s
    intro i
    have := glue_weighted seed (circ s) rowOut rowIn colOut colIn z i (fun _ => 1)
    simp only [h', mul_zero, sum_const_zero, one_mul, seed_col, J i.val i.isLt, J', sub_zero, add_zero] at this
    rw [← mul_sum] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    push_cast at this
    linarith
  have K : ∀ i a, z (i, a) = z (i, 7) * null a := by
    intro i
    apply seed_kernel (fun b => z (i, b))
    intro a
    have := glue_apply seed (circ s) rowOut rowIn colOut colIn z i a
    have S0' : ∀ j, ∑ b, z (j, b) = 0 := fun j => congrFun S0 j
    simp only [h', J i.val i.isLt, J', S0', mul_zero, sum_const_zero, sub_zero, add_zero] at this
    exact this.symm
  have pull : ∀ (F : Fin 14 → ℤ) (j : Fin (7 * s + 1)), ∑ b, (F b : ℝ) * z (j, b) =
      z (j, 7) * ((∑ b, null b * F b : ℤ) : ℝ) := by
    intro F j
    push_cast; rw [mul_sum]
    apply sum_congr rfl; intro b _; rw [K j b]; ring
  have step : ∀ n (hn : n < 7 * s + 1), z (⟨n, hn⟩, 7) = (-2) ^ n * z (⟨0, by omega⟩, 7) := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      have hn' : n < 7 * s + 1 := by omega
      have := J n hn'
      unfold jump ext at this
      simp only [hn, hn', dite_true, ite_true, pull, null_colOut, null_colIn] at this
      rw [ih hn'] at this
      push_cast at this
      rw [pow_succ]; linarith
  refine ⟨z (⟨0, by omega⟩, 7), fun y => ?_⟩
  obtain ⟨⟨n, hn⟩, a⟩ := y
  rw [K, step n hn]; unfold long; ring

lemma long_injective (t : ℕ) : Function.Injective (long : Fin t × Fin 14 → ℝ) := by
  have odd : ∀ a : Fin 14, ∀ d : ℤ, null a ≠ 2 * d := by intro a d; unfold null; omega
  have key : ∀ (i j : Fin t) (a b : Fin 14), i.val ≤ j.val → long (i, a) = long (j, b) → (i, a) = (j, b) := by
    intro i j a b hij h
    unfold long at h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    simp only at h
    rw [hd, pow_add, mul_assoc] at h
    have h2 := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-2 : ℝ) ≠ 0)) h
    have h3 : null a = (-2) ^ d * null b := by exact_mod_cast h2
    rcases d with _ | d
    · have e1 : i = j := Fin.ext (by omega)
      have e2 : a = b := by
        unfold null at h3; apply Fin.ext; simp at h3; omega
      rw [e1, e2]
    · exfalso; apply odd a (-(-2) ^ d * null b)
      rw [h3, pow_succ]; ring
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  rcases le_total i.val j.val with hij | hij
  · exact key i j a b hij h
  · exact (key j i b a hij h.symm).symm

end MarginSquare
