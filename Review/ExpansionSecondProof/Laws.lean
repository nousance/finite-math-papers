module

public import Review.ExpansionSecondProof.Letter

@[expose] public section

/-! # The three families of letter laws -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open ZMod (stdAddChar)
open scoped Classical

/-- Masses of 0, 1, −1 for an original letter. -/
def orig (ρ δ : ℝ) : Fin 5 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ), 0, 0]

/-- A symmetric law on 0, 2, −2 with mass p at zero. -/
def sparse (p : ℝ) : Fin 5 → ℝ := ![p, 0, 0, (1-p)/2, (1-p)/2]

/-- A symmetric law on 0, 1, −1 with total mass β/2 off zero. -/
def lazy (β : ℝ) : Fin 5 → ℝ := ![1-β/2, β/4, β/4, 0, 0]

theorem law_orig {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) : Law (orig ρ δ) where
  nonneg a := by
    have h := abs_le.mp hδ
    fin_cases a
    · exact hρ
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
    · exact le_rfl
    · exact le_rfl
  sum_one := by simp [orig, Fin.sum_univ_five]; ring

theorem law_sparse {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : Law (sparse p) where
  nonneg a := by
    fin_cases a <;> simp [sparse] <;> linarith
  sum_one := by simp [sparse, Fin.sum_univ_five]; ring

theorem law_lazy {β : ℝ} (h : 0 ≤ β) (h' : β ≤ 1) : Law (lazy β) where
  nonneg a := by
    fin_cases a <;> simp [lazy] <;> linarith
  sum_one := by simp [lazy, Fin.sum_univ_five]; ring

variable {q : ℕ} [NeZero q]

theorem char_neg (t : ZMod q) : (stdAddChar (-t) : ℂ) = starRingEnd ℂ (stdAddChar t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, norm_char]
  simp

theorem char_add_neg (t : ZMod q) :
    (stdAddChar t : ℂ) + stdAddChar (-t) = ((2 - 4 * sn t : ℝ) : ℂ) := by
  rw [char_neg, Complex.add_conj]
  congr 1
  unfold sn
  ring

theorem phi_lazy (β : ℝ) (t : ZMod q) : phi (lazy β) t = ((1 - β * sn t : ℝ) : ℂ) := by
  have h := char_add_neg t
  simp only [phi, Fin.sum_univ_five, lazy, val]
  simp only [Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
    AddChar.map_zero_eq_one, Complex.ofReal_zero, add_zero, neg_mul]
  calc _ = ((1 - β/2 : ℝ) : ℂ) * 1 + ((β/4 : ℝ) : ℂ) * (stdAddChar t + stdAddChar (-t)) := by ring
    _ = _ := by rw [h]; push_cast; ring

theorem phi_sparse (p : ℝ) (t : ZMod q) :
    phi (sparse p) t = ((1 - 2 * (1-p) * sn (2 * t) : ℝ) : ℂ) := by
  have h := char_add_neg (2 * t)
  simp only [phi, Fin.sum_univ_five, sparse, val]
  simp only [Matrix.cons_val, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_mul,
    AddChar.map_zero_eq_one, Complex.ofReal_zero, add_zero, neg_mul]
  calc _ = (p : ℂ) * 1 + (((1-p)/2 : ℝ) : ℂ) * (stdAddChar (2*t) + stdAddChar (-(2*t))) := by ring
    _ = _ := by rw [h]; push_cast; ring

theorem norm_phi_orig_sq (ρ δ : ℝ) (t : ZMod q) :
    ‖phi (orig ρ δ) t‖ ^ 2 = 1 - 4 * ρ * (1 - ρ) * sn t -
      4 * ((1-ρ)*(1/2+δ)) * ((1-ρ)*(1/2-δ)) * sn (2 * t) := by
  set z : ℂ := stdAddChar t with hz
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [norm_char, Complex.normSq_apply] at this
    nlinarith
  have h2 : sn (2 * t) = 2 * z.im ^ 2 / 2 := by
    unfold sn
    rw [two_mul, AddChar.map_add_eq_mul, ← hz, Complex.mul_re]
    nlinarith
  have h1 : sn t = (1 - z.re) / 2 := rfl
  have hp : phi (orig ρ δ) t = ((ρ + (1-ρ) * z.re : ℝ) : ℂ) +
      (((1-ρ) * (2*δ) * z.im : ℝ) : ℂ) * Complex.I := by
    simp only [phi, Fin.sum_univ_five, orig, val]
    simp only [Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      AddChar.map_zero_eq_one, Complex.ofReal_zero, add_zero, neg_mul, char_neg, ← hz]
    apply Complex.ext <;> simp <;> ring
  rw [hp, Complex.sq_norm, Complex.normSq_add_mul_I, h1, h2]
  linear_combination (1-ρ)^2 * hn

/-- The bound on original transforms used at large orders. -/
theorem norm_phi_orig_sq_le {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (t : ZMod q) :
    ‖phi (orig ρ δ) t‖ ^ 2 ≤ 1 - (1-ρ)^2 * (1 - 4*δ^2) * sn (2 * t) := by
  rw [norm_phi_orig_sq]
  have : 0 ≤ 4 * ρ * (1 - ρ) * sn t :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sn_nonneg t)
  nlinarith

theorem mild_of_sq {l : Fin 5 → ℝ} {a : ℝ}
    (h : ∀ (q : ℕ) [NeZero q] (t : ZMod q), ‖phi l t‖ ^ 2 ≤ 1 - 2 * a * sn (2 * t)) :
    Mild a l := by
  intro q _ t
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  calc ‖phi l t‖ ^ 2 ≤ 1 - 2 * a * sn (2 * t) := h q t
    _ ≤ Real.exp (-(2 * a * sn (2 * t))) := by
      have := Real.add_one_le_exp (-(2 * a * sn (2 * t))); linarith
    _ = Real.exp (-(a * sn (2 * t))) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

theorem mild_orig {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/10) (hδ : |δ| ≤ 1/10) :
    Mild (1/20) (orig ρ δ) := by
  apply mild_of_sq
  intro q _ t
  refine (norm_phi_orig_sq_le hρ (by linarith) t).trans ?_
  have h₁ : δ ^ 2 ≤ (1/10) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have h₂ : (9/10 : ℝ) ^ 2 ≤ (1-ρ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h₃ : (1/10 : ℝ) ≤ (1-ρ)^2 * (1 - 4*δ^2) := by nlinarith
  nlinarith [sn_nonneg (2 * t)]

theorem mild_sparse {p : ℝ} (hp : 7/10 ≤ p) (hp' : p ≤ 19/20) : Mild (1/20) (sparse p) := by
  intro q _ t
  have h0 := sn_nonneg (2 * t)
  have h1 := sn_le_one (2 * t)
  rw [phi_sparse, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
  have := Real.add_one_le_exp (-(1/20 * sn (2 * t)))
  nlinarith

end FiniteMath.SecondTerm
end
