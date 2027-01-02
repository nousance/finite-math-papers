module

public import FiniteMath.ExactWalk.Equality
public import FiniteMath.ExactWalk.RealWalk
public import Review.WalkRangeProof.Pair

@[expose] public section

/-!
# The comparison through step probability one eighth

The factor is the smaller of 2α and 1/√(8p). We check the numerical conditions between
1/32 and 1/10. Below 1/32 the earlier theorem supplies the correlated pair, and from
1/10 on the Fourier comparison holds for every matrix.
-/

noncomputable section
namespace LazyWalk.Range

open Finset Matrix
open scoped Classical

variable {p : ℝ}

/-- The reciprocal of the sharp base. -/
def factor (p : ℝ) : ℝ := min (2 * mergeAlpha p) (1 / √(8 * p))

lemma factor_pos (hp : 0 < p) : 0 < factor p := by
  have := mergeAlpha_pos p
  exact lt_min (by positivity) (by positivity)

lemma factor_sq_le (hp : 0 < p) : factor p ^ 2 * (8 * p) ≤ 1 := by
  have h₁ : factor p ^ 2 ≤ (1 / √(8 * p)) ^ 2 :=
    pow_le_pow_left₀ (factor_pos hp).le (min_le_right _ _) 2
  have h₂ : (1 / √(8 * p)) ^ 2 = 1 / (8 * p) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [h₂] at h₁
  calc _ ≤ 1 / (8 * p) * (8 * p) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = 1 := by field_simp

private lemma sixth_power (h₁ : 23 / 500 ≤ p) (h₂ : p ≤ 1 / 10) :
    2537 / 100000 ≤ p * (1 - 2 * p) ^ 6 := by
  have h3 : 0 ≤ p - 23/500 := by linarith
  have h4 : 0 ≤ 1/10 - p := by linarith
  have he : p * (1 - 2 * p) ^ 6 - 2537 / 100000 = (3198492043484608/10460353203)*(1/10 - p)^7 + (115085879040169600/10460353203)*(p - 23/500)^1*(1/10 - p)^6 + (165786052471360000/3486784401)*(p - 23/500)^2*(1/10 - p)^5 + (915844267880000000/10460353203)*(p - 23/500)^3*(1/10 - p)^4 + (872213633000000000/10460353203)*(p - 23/500)^4*(1/10 - p)^3 + (145572685000000000/3486784401)*(p - 23/500)^5*(1/10 - p)^2 + (101474125000000000/10460353203)*(p - 23/500)^6*(1/10 - p)^1 + (6596875000000000/10460353203)*(p - 23/500)^7 := by ring
  rw [← sub_nonneg, he]
  positivity

private lemma alpha_mono {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1 / 8) :
    mergeAlpha y ≤ mergeAlpha x := by
  unfold mergeAlpha
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 4 - 6 * (x + y))]

/-- The third moment condition and the numerical gain, between 1/32 and 1/10. -/
private lemma moment_and_gain (h₁ : 1 / 32 ≤ p) (h₂ : p ≤ 1 / 10) :
    factor p * cube ≤ (1 - 2 * p) ^ 3 ∧ factor p ≤ 111 / 100 * (2 * (1 - 2 * p) ^ 3) := by
  have hp : 0 < p := by linarith
  have hq : 0 < 1 - 2 * p := by linarith
  have hf := factor_pos hp
  rcases le_total p (23 / 500) with h | h
  · have h₃ : factor p ≤ 2 * mergeAlpha p := min_le_left _ _
    have h3 : 0 ≤ p - 1 / 32 := by linarith
    have h4 : 0 ≤ 23 / 500 - p := by linarith
    have h34 := mul_nonneg h3 h4
    constructor
    · refine (mul_le_mul_of_nonneg_right h₃ (by unfold cube; norm_num)).trans ?_
      unfold cube mergeAlpha
      nlinarith [mul_nonneg h34 hp.le, mul_nonneg h34 h4]
    · refine h₃.trans ?_
      unfold mergeAlpha
      nlinarith [mul_nonneg h34 hp.le, mul_nonneg h34 h4]
  · have h₃ := sixth_power h h₂
    have h₄ := factor_sq_le hp
    have h₅ : factor p ^ 2 * (8 * (2537 / 100000)) ≤ (1 - 2 * p) ^ 6 := by
      have h₆ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 8 * factor p ^ 2)
      have h₇ := mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (1 - 2 * p) ^ 6)
      linarith
    constructor
    · refine le_of_sq_le_sq ?_ (by positivity)
      calc (factor p * cube) ^ 2 = factor p ^ 2 * cube ^ 2 := by ring
        _ ≤ factor p ^ 2 * (8 * (2537 / 100000)) :=
          mul_le_mul_of_nonneg_left (by unfold cube; norm_num) (by positivity)
        _ ≤ _ := h₅.trans_eq (by ring)
    · refine le_of_sq_le_sq ?_ (by positivity)
      have h₆ : factor p ^ 2 * 1 ≤ factor p ^ 2 * ((111 / 100) ^ 2 * 4 * (8 * (2537 / 100000))) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      calc factor p ^ 2 ≤ (111 / 100) ^ 2 * 4 * (factor p ^ 2 * (8 * (2537 / 100000))) := by
            linarith
        _ ≤ (111 / 100) ^ 2 * 4 * (1 - 2 * p) ^ 6 :=
          mul_le_mul_of_nonneg_left h₅ (by norm_num)
        _ = _ := by ring

private lemma numbers (h₁ : 1 / 32 ≤ p) (h₂ : p ≤ 1 / 10) : Numbers p (factor p) := by
  have hp : 0 < p := by linarith
  have hq : 0 < 1 - 2 * p := by linarith
  have hf := factor_pos hp
  have ha := mergeAlpha_pos p
  have hlow : 33 / 50 ≤ mergeAlpha p := by
    refine le_trans ?_ (alpha_mono h₂ (by norm_num))
    norm_num [mergeAlpha]
  have hinv : 1 / mergeAlpha p ≤ 50 / 33 := by
    rw [div_le_div_iff₀ ha (by norm_num)]
    linarith
  have hone : 1 ≤ 1 / mergeAlpha p := by
    rw [le_div_iff₀ ha]
    unfold mergeAlpha
    nlinarith
  refine ⟨(min_le_left _ _).trans_lt ?_, by linarith, ?_⟩
  · unfold mergeAlpha
    nlinarith
  · have h₃ : factor p / (2 * (1 - 2 * p) ^ 3) ≤ 111 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      exact (moment_and_gain h₁ h₂).2
    have h₄ : Real.log (factor p / (2 * (1 - 2 * p) ^ 3)) ≤ Real.log (111 / 100) :=
      Real.log_le_log (by positivity) h₃
    have h₅ : 6 * Real.log (111 / 100) < Real.log 2 := by
      have h₆ : Real.log ((111 / 100) ^ 6) < Real.log 2 :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rwa [Real.log_pow] at h₆
    have h₇ : 1 / 6 ≤ (1 - (1 / mergeAlpha p - 1) ^ 2) / 4 := by nlinarith
    have h₈ : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith

variable {N : Type} [Fintype N]

/-- The reverse inequality always supplies a correlated pair. -/
theorem hasPair (hp : 0 < p) (hle : p ≤ 1 / 8) (b : N → ℚ) : HasPair p (factor p) b := by
  rcases le_or_gt p (1 / 32) with h | h
  · intro J _ B hr hm hrev
    have hl : HasLargePair p b := Exact.large_pair hp h b
    obtain ⟨i, j, hij, hc⟩ := hl B hr hm (hrev.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (factor_pos hp).le (min_le_left _ _) _) hm.le))
    exact ⟨i, j, hij, (mergeAlpha_gap_32 h).2.trans hc⟩
  · rcases le_or_gt p (1 / 10) with h' | h'
    · have hf := factor_pos hp
      have hsq := factor_sq_le hp
      apply pair_of_full hp (by linarith) hf (numbers h.le h')
      intro I n a J hJ
      have hs : 0 < factor p ^ 2 := by positivity
      have hup : factor p ^ 2 ≤ 25 / 8 := by
        have h₁ : factor p ≤ 2 * (451 / 512) := (min_le_left _ _).trans (by
          have := alpha_mono h.le (by linarith)
          have h₂ : mergeAlpha (1 / 32) = 451 / 512 := by norm_num [mergeAlpha]
          linarith)
        nlinarith
      have hdown : 5 / 4 ≤ factor p ^ 2 := by
        have h₁ : 5 / 4 ≤ (2 * mergeAlpha p) ^ 2 := by
          have h₂ : 33 / 50 ≤ mergeAlpha p := by
            refine le_trans ?_ (alpha_mono h' (by norm_num))
            norm_num [mergeAlpha]
          nlinarith
        have h₂ : 5 / 4 ≤ (1 / √(8 * p)) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
          linarith
        rcases min_choice (2 * mergeAlpha p) (1 / √(8 * p)) with hc | hc
        · rw [factor, hc]; exact h₁
        · rw [factor, hc]; exact h₂
      refine compare_full (a₀ := 1 / factor p ^ 2) hp.le ?_ ?_ ?_ hf ?_
        (moment_and_gain h.le h').1 J hJ
      · rw [le_div_iff₀ hs]; linarith
      · rw [div_le_iff₀ hs]; linarith
      · rw [le_div_iff₀ hs]; linarith
      · field_simp
    · intro J _ B hr hm hrev
      exfalso
      have hf := factor_pos hp
      obtain ⟨a, hrel, htop⟩ := exists_columns B
      have h₁ := compare_large (a := a) univ h'.le hle
      rw [rk_univ htop] at h₁
      have h₂ : lazyMass p B = lazyInt p a univ := by
        have h := lazyMass_eq_lazyInt hrel id Function.injective_id p
        rwa [image_id, Matrix.submatrix_id_id] at h
      have h₃ : (factor p ^ B.rank * topInt a univ) ^ 2 ≤ lazyInt p a univ ^ 2 := by
        calc _ = (factor p ^ 2) ^ B.rank * topInt a univ ^ 2 := by ring
          _ ≤ (factor p ^ 2) ^ B.rank * ((8 * p) ^ B.rank * lazyInt p a univ ^ 2) :=
            mul_le_mul_of_nonneg_left h₁ (by positivity)
          _ = (factor p ^ 2 * (8 * p)) ^ B.rank * lazyInt p a univ ^ 2 := by rw [mul_pow]; ring
          _ ≤ 1 * lazyInt p a univ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by positivity) (factor_sq_le hp)) (sq_nonneg _)
          _ = _ := one_mul _
      have h₄ := (le_abs_self _).trans
        (abs_le_of_sq_le_sq h₃ (lazyInt_nonneg hp.le (by linarith) a univ))
      have h₅ := mul_lt_mul_of_pos_left (signMass_lt_topInt (b := b) hrel htop hr)
        (pow_pos hf B.rank)
      rw [h₂] at hrev
      linarith

/-- The sharp comparison and its equality cases for rational matrices. -/
theorem range_compare (hp : 0 < p) (hle : p ≤ 1 / 8) {I : Type} [Fintype I]
    (A : Matrix N I ℚ) (b : N → ℚ) :
    factor p ^ A.rank * signMass A b ≤ lazyMass p A ∧
      (factor p ^ A.rank * signMass A b = lazyMass p A →
        b = 0 ∧ Exact.Paired A ∧ (0 < A.rank → factor p = 2 * mergeAlpha p)) :=
  compare_of_pairs hp (by linarith) (factor_pos hp) (min_le_left _ _) (hasPair hp hle b) A

end LazyWalk.Range
