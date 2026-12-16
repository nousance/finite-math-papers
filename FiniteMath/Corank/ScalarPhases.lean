module

public import FiniteMath.Corank.ScalarNear

@[expose] public section

/-!
# Separation of the phases in the binary moment

For a fixed finite family of distinct unit phases there is a positive
gap between 2 and the norm of every sum of two different phases.
Compare each phase with a maximizing one.  This gives a uniform
exponential saving on all the other summands, even when the two
coefficients are arbitrary complex numbers.
-/

noncomputable section
namespace Scalar
open scoped ComplexConjugate

private lemma pair_lt {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    ‖z + w‖ < 2 := by
  have hp : 0 < ‖z - w‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have h : ‖z+w‖ ^ 2 + ‖z-w‖ ^ 2 = 4 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz, hw]
    ring
  nlinarith

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma phase_gap (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hinj : Function.Injective z) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j → ‖z i + z j‖ ≤ 2 - d := by
  classical
  let f (p : ι × ι) : ℝ := if p.1 = p.2 then 0 else ‖z p.1 + z p.2‖
  obtain ⟨p, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hlt : f p < 2 := by
    unfold f
    split
    · norm_num
    · exact pair_lt (hz _) (hz _) (hinj.ne ‹_›)
  refine ⟨2 - f p, by linarith, fun i j hij => ?_⟩
  rw [sub_sub_cancel]
  simpa [f, hij] using hmax (i,j) (Finset.mem_univ _)

private lemma nonmax_square {a b z w : ℂ} {A B d : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hd : ‖z+w‖ ≤ 2-d)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hmax : ‖a + z*b‖^2 ≤ ‖a + w*b‖^2) :
    ‖a + z*b‖^2 ≤ (A+B)^2 - d*A*B := by
  have hA : 0 ≤ A := (norm_nonneg a).trans ha
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  have hD : 0 ≤ 2-d := (norm_nonneg _).trans hd
  have hcross : ((z+w)*b*conj a).re ≤ (2-d)*B*A := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    gcongr
  rw [add_mul, add_mul, Complex.add_re] at hcross
  rw [norm_square hz, norm_square hw] at hmax
  rw [norm_square hz]
  linarith only [hcross, hmax, pow_le_pow_left₀ (norm_nonneg _) ha 2,
    pow_le_pow_left₀ (norm_nonneg _) hb 2]

private lemma nonmax_moment {a b z w : ℂ} {A B d s : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hd : ‖z+w‖ ≤ 2-d) (hd' : 0 < d)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hT : A + B ≤ 2)
    (hs : 0 ≤ s) (hs' : s / 2 ≤ A * B)
    (hmax : ‖a + z*b‖^2 ≤ ‖a + w*b‖^2) (k : ℕ) :
    ‖a + z*b‖^(2*k) ≤ (A+B)^(2*k) * Real.exp (-(d/8 * (k*s))) := by
  have hT0 : 0 ≤ A+B := by linarith [norm_nonneg a, norm_nonneg b]
  have hT2 := pow_le_pow_left₀ hT0 hT 2
  have h : ‖a + z*b‖^2 ≤ (A+B)^2 * Real.exp (-(d/8*s)) := by
    calc
      _ ≤ (A+B)^2 - d*A*B := nonmax_square hz hw hd ha hb hmax
      _ ≤ (A+B)^2 * (-(d/8*s) + 1) := by
        linarith only [mul_le_mul_of_nonneg_left hs' hd'.le,
          mul_le_mul_of_nonneg_left hT2 (mul_nonneg hd'.le hs)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _)
  rw [pow_mul, pow_mul, show -(d/8 * (k*s)) = (k : ℝ) * (-(d/8*s)) by ring,
    Real.exp_natCast_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h k

/-- At most one phase need be estimated by the full aligned moment. -/
theorem separated_moment (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {d : ℝ} (hd : 0 < d) (hgap : ∀ i j, i ≠ j → ‖z i + z j‖ ≤ 2 - d)
    {a b : ℂ} {A B s : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hT : A + B ≤ 2)
    (hs : 0 ≤ s) (hs' : s / 2 ≤ A * B) (k : ℕ) :
    ∑ i, ‖a + z i * b‖^(2*k) ≤
      (A+B)^(2*k) * (1 + ((Fintype.card ι:ℝ)-1) * Real.exp (-(d/8 * (k*s)))) := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖a + z i * b‖^2) Finset.univ_nonempty
  have hj' : ‖a + z j * b‖^(2*k) ≤ (A+B)^(2*k) := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, one_mul]
    exact add_le_add ha hb
  have hrest := Finset.sum_le_card_nsmul (Finset.univ.erase j)
    (fun i => ‖a + z i * b‖^(2*k)) ((A+B)^(2*k) * Real.exp (-(d/8 * (k*s))))
    (fun i hi => nonmax_moment (hz i) (hz j) (hgap i j (Finset.mem_erase.mp hi).1) hd
      ha hb hT hs hs' (hmax i (Finset.mem_univ _)) k)
  rw [nsmul_eq_mul, Finset.card_erase_of_mem hj, Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hrest
  rw [← Finset.sum_erase_add _ _ hj]
  exact (add_le_add hrest hj').trans_eq (by ring)

end Scalar
