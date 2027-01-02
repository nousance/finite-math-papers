module

public import Review.ExpansionSecondProof.MeanMain

@[expose] public section

/-! # The mean number of sign words: the final estimate -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n r : ℕ}

theorem cancel_pow {lo b v C X : ℝ} (hlo : 0 < lo) (hb : 0 ≤ b) (hbv : b ≤ lo * v) (hC : 0 ≤ C)
    (h : lo^n * X ≤ C * b^n) : X ≤ C * v^n := by
  refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hlo n)
  calc C * b^n ≤ C * (lo*v)^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbv n) hC
    _ = _ := by rw [mul_pow]; ring

/-- The mean for a window of laws. -/
theorem mean_window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    (n:ℝ) * δ^2 ≤ T → ∀ m, m + 1 = n →
      |mean (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ)
        (fun A => ((signs A).card : ℝ)) -
        (colMean ρ δ m + (2 * m * (1-ρ)^(m+1) + 2 * tripleMean ρ δ m (m+1)))| ≤ 8 * nu^(m+1) := by
  obtain ⟨w₁, hw₁, h₁⟩ := two_terms_window T
  obtain ⟨w₂, hw₂, h₂⟩ := low_rank T (c := 0.3) (by norm_num)
  obtain ⟨w₃, hw₃, h₃⟩ := singular_window T
  have hnu : 0 < nu := lt_trans (by norm_num) nu_gt
  obtain ⟨w₄, hw₄, hw₄'⟩ : ∃ w₄ > 0, theta / nu < 1/2 - 2*w₄ :=
    ⟨(1/2 - theta/nu)/4, by linarith [theta_nu], by linarith [theta_nu]⟩
  refine ⟨min (min w₁ w₂) (min w₃ (min w₄ (1/1000))),
    lt_min (lt_min hw₁ hw₂) (lt_min hw₃ (lt_min hw₄ (by norm_num))), ?_⟩
  filter_upwards [h₁, h₂, (tendsto_sub_atTop_nat 1).eventually h₃,
    eventually_absorb 460 8 1 (a := 0.502002) (b := nu) (by norm_num) (lt_trans (by norm_num) nu_gt),
    eventually_absorb 230 7 1 (a := 0.501) (b := nu) (by norm_num) (lt_trans (by norm_num) nu_gt),
    eventually_absorb 100 7 1 (a := 0.501) (b := nu) (by norm_num) (lt_trans (by norm_num) nu_gt),
    eventually_absorb 2200 12 1 (a := 0.502002) (b := nu) (by norm_num)
      (lt_trans (by norm_num) nu_gt)]
    with n h₁ h₂ h₃ a₂ a₃ a₄ a₅ ρ δ hρ hρ' hδ hT m hm
  subst hm
  rw [Nat.add_sub_cancel] at a₂ a₃ a₄ a₅ h₃
  simp only [le_min_iff] at hρ' hδ
  obtain ⟨⟨r₁, r₂⟩, r₃, r₄, r₅⟩ := hρ'
  obtain ⟨⟨d₁, d₂⟩, d₃, d₄, d₅⟩ := hδ
  set w := min w₄ (1/1000) with hw
  have hW : Win w ρ δ := ⟨hρ, le_min r₄ r₅, le_min d₄ d₅⟩
  have hw' : w ≤ 1/1000 := min_le_right _ _
  have hw'' : w ≤ w₄ := min_le_left _ _
  have hl := hW.law (by linarith)
  have hc (a) : entry3 ρ δ a ≤ 0.501 := (hW.letter_le (by linarith) a).trans (by linarith)
  have hlaw := Law.weight (ι := Fin m) fun _ => Law.weight (ι := Fin (m+1)) fun _ => hl
  have hTm : (m:ℝ) * δ^2 ≤ T := by
    refine le_trans ?_ hT
    push_cast
    nlinarith [sq_nonneg δ]
  have s₁ := (le_abs_self _).trans (h₁ ρ δ hρ r₁ d₁ hT).2.2.2
  have s₂ := h₂ ρ δ hρ r₂ d₂ hT
  have s₃ := h₃ ρ δ hρ r₃ d₃ hTm
  have hlo : 0 < 1/2 - 2*w := by linarith
  have hth : 0 < theta := lt_trans (by norm_num) theta_gt
  -- the two counts
  have b₁ := cancel_pow (C := 1) hlo (by norm_num : (0:ℝ) ≤ 0.3)
    (show (0.3:ℝ) ≤ (1/2 - 2*w) * nu by nlinarith [nu_gt]) zero_le_one
    (((mean_low (m := m) hW hw').trans s₂).trans_eq (one_mul _).symm)
  have b₆ := cancel_pow (C := 3) hlo hth.le
    (show theta ≤ (1/2 - 2*w) * nu from by
      rw [← div_le_iff₀ hnu]; linarith) (by norm_num) ((mean_high (m := m) hW hw').trans s₁)
  -- polynomial factors
  set Y : ℝ := ((m+1:ℕ):ℝ) + 1 with hY
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hmY : (m:ℝ) + 1 ≤ Y := by rw [hY]; push_cast; linarith
  have hY1 : 1 ≤ Y := by linarith
  have hκ : ((K (m+1)).card : ℝ) ≤ 10 * Y^4 := card_Q_le (m+1)
  have hκ₀ : (0:ℝ) ≤ (K (m+1)).card := Nat.cast_nonneg _
  have hg : ((J m).card : ℝ) ≤ 5 * Y^3 := (card_J_le m).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hmY 3) (by norm_num))
  have hg₀ : (0:ℝ) ≤ (J m).card := Nat.cast_nonneg _
  set e : ℝ := 0.501^m with he
  have he₀ : 0 ≤ e := by positivity
  have hee : (2:ℝ)^(m+1) * (e * e) = 2 * 0.502002^m := by
    rw [he, pow_succ, ← mul_pow, show (0.502002:ℝ) = 2 * (0.501 * 0.501) by norm_num, mul_pow 2]
    ring
  have hY4 : (0:ℝ) ≤ Y^4 := by positivity
  have hY3 : (0:ℝ) ≤ Y^3 := by positivity
  have s₄ : mass (weight fun _ : Fin m => weight fun _ : Fin m => entry3 ρ δ) (fun M => rk M < m) ≤
      23 * Y^4 * e := s₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) hmY 4) (by norm_num)) he₀)
  have h2 : (0:ℝ) ≤ 2^(m+1) := by positivity
  have b₂ : ∑ q ∈ K (m+1), 2^(m+1) *
      mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ)
        (fun A => Rel A (lv q) ∧ rk A < m) ≤ nu^(m+1) := by
    refine le_trans ?_ a₂
    refine (sum_le_card_nsmul _ _ (2^(m+1) * (e * (23 * Y^4 * e))) fun q hq => ?_).trans ?_
    · exact mul_le_mul_of_nonneg_left ((mass_rel_def hl hc (by norm_num) (lv_ne_zero' hq)).trans
        (mul_le_mul_of_nonneg_left s₄ he₀)) h2
    · rw [nsmul_eq_mul]
      calc _ ≤ 10 * Y^4 * (2^(m+1) * (e * (23 * Y^4 * e))) :=
            mul_le_mul_of_nonneg_right hκ (by positivity)
        _ = 230 * Y^8 * (2^(m+1) * (e * e)) := by ring
        _ = 460 * Y^8 * 0.502002^m := by rw [hee]; ring
        _ ≤ _ := le_rfl
  have b₃ : 2 * ((J m).card : ℝ) *
      mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ) (fun A => rk A < m) ≤
      nu^(m+1) := by
    refine le_trans ?_ a₃
    calc _ ≤ 2 * (5 * Y^3) * (23 * Y^4 * e) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num)) ((mass_def_le hl).trans s₄)
            (mass_nonneg hlaw.nonneg _) (by positivity)
      _ = 230 * Y^7 * e := by ring
      _ ≤ _ := le_rfl
  have b₄ : 2 * ((J m).card : ℝ) *
      mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ) Hit ≤ nu^(m+1) := by
    refine le_trans ?_ a₄
    calc _ ≤ 2 * (5 * Y^3) * (10 * Y^4 * e) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num))
            ((mass_hit_le hl hc (by norm_num)).trans (mul_le_mul_of_nonneg_right hκ he₀))
            (mass_nonneg hlaw.nonneg _) (by positivity)
      _ = 100 * Y^7 * e := by ring
      _ ≤ _ := le_rfl
  have b₅ : (((K (m+1)).card : ℝ) + 1) * 2^(m+1) *
      mass (weight fun _ : Fin m => weight fun _ : Fin (m+1) => entry3 ρ δ) Two ≤ nu^(m+1) := by
    refine le_trans ?_ a₅
    have hY41 : 1 ≤ Y^4 := one_le_pow₀ hY1
    have e₁ : ((0.501:ℝ)^2)^m = e * e := by rw [he, ← mul_pow]; norm_num
    calc _ ≤ (11 * Y^4) * 2^(m+1) * ((10 * Y^4)^2 * (e * e)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) h2) ?_
            (mass_nonneg hlaw.nonneg _) (by positivity)
          refine (mass_two_le hl hc (by norm_num)).trans ?_
          rw [e₁]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ₀ hκ 2) (by positivity)
      _ = 1100 * Y^12 * (2^(m+1) * (e * e)) := by ring
      _ = 2200 * Y^12 * 0.502002^m := by rw [hee]; ring
      _ ≤ _ := le_rfl
  rw [← mean_colPart hl, ← mean_rowPart hl, ← mean_add, ← mean_sub]
  refine (abs_mean_le hlaw.nonneg _).trans ((mean_mono hlaw.nonneg pointwise).trans ?_)
  rw [mean_err]
  dsimp only
  linarith

theorem colMean_fair (m : ℕ) : colMean 0 0 m =
    ((m+1:ℕ):ℝ) * m + 8 * (m+1).choose 4 * (3/4)^(m+1) := by
  have hv (k j c) (h : (univ.filter fun b : Fin k → Bool =>
      ∑ i : Fin k, (if (i:ℕ) < j then -1 else 1) * bv (b i) = 0).card = c) :
      vk 0 0 k j = c * (1/2)^k := by rw [vk_fair, h]
  unfold colMean
  rw [hv 2 0 2 (by decide), hv 2 1 2 (by decide), hv 4 0 6 (by decide), hv 4 1 6 (by decide),
    hv 4 2 6 (by decide)]
  have h₁ : (((2:ℕ):ℝ) * (1/2)^2)^m = (1/2)^m := by norm_num
  have h₂ : (((6:ℕ):ℝ) * (1/2)^4)^m = (3/8)^m := by norm_num
  have h₃ : (2:ℝ)^m * (1/2)^m = 1 := by rw [← mul_pow]; norm_num
  have h₄ : (3/4:ℝ)^m = 2^m * (3/8)^m := by rw [← mul_pow]; norm_num
  have h₅ : (((m+1).choose 2 : ℕ) : ℝ) * 2 = ((m+1:ℕ):ℝ) * m := by
    have := Nat.triangle_succ m
    have h : (m+1).choose 2 * 2 = (m+1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel]
      exact (Nat.even_mul_succ_self m).two_dvd.trans (dvd_of_eq (mul_comm _ _))
    exact_mod_cast h
  rw [h₁, h₂, pow_succ (3/4:ℝ), h₄]
  linear_combination (2 * ((m+1).choose 2 : ℝ)) * h₃ + h₅

end FiniteMath.SecondTerm
end
