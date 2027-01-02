module

public import Review.ExpansionSecondProof.LongSquare

@[expose] public section

/-! # Singular squares outside pairs and fours -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n : ℕ}

/-- The base below 3/8. -/
def theta : ℝ := 3/8 * Real.exp (-(5/10^12))

theorem theta_lt : theta < 3/8 := by
  unfold theta
  have : Real.exp (-(5/10^12 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

theorem theta_gt : 0.37 < theta := by
  unfold theta
  have := Real.add_one_le_exp (-(5/10^12 : ℝ))
  linarith

theorem cost_theta : Real.exp (-cost) / 2 < theta := by
  unfold theta cost
  have h : Real.exp (-(Real.log (4/3) + 1/10^11)) = 3/4 * Real.exp (-(1/10^11)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [h]
  have : Real.exp (-(1/10^11 : ℝ)) < Real.exp (-(5/10^12)) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

theorem Paired.of_proportional {z z' : Fin m → ℤ} (hz : z ≠ 0) (h : Paired z')
    (hp : ∀ k, z k ≠ 0 → z' k ≠ 0 ∧ ∀ j, z k * z' j = z' k * z j) : Paired z := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  have hk : z k ≠ 0 := hk
  obtain ⟨hk', hp'⟩ := hp k hk
  have hs (j) : z' j ≠ 0 ↔ z j ≠ 0 := by
    constructor
    · intro hj h0
      have := hp' j
      rw [h0, mul_zero] at this
      exact hj ((mul_eq_zero.mp this).resolve_left hk)
    · exact fun hj => (hp j hj).1
  obtain ⟨hc, c, hc₀, hc'⟩ := h
  refine ⟨?_, |z k|, abs_pos.mpr hk, fun j hj => ?_⟩
  · simpa only [hs] using hc
  · have h₁ := congrArg abs (hp' j)
    rw [abs_mul, abs_mul, hc' j ((hs j).mpr hj), hc' k hk'] at h₁
    have : c * |z k| = c * |z j| := by linear_combination h₁
    exact (mul_left_cancel₀ hc₀.ne' this).symm

/-- The singularity probability outside pairs and fours has upper base below 3/8. -/
theorem outside_window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    (n:ℝ) * δ^2 ≤ T →
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
        (fun M => rk M < n ∧ (∀ z, Rel M z → ¬ Paired z) ∧
          ∀ z, Rel (flip3 M) z → ¬ Paired z) ≤ theta ^ n := by
  obtain ⟨θ', hθ₁, hθ₂⟩ := exists_between (max_lt cost_theta (lt_trans (by norm_num) theta_gt) :
    max (Real.exp (-cost) / 2) 0.36 < theta)
  obtain ⟨hθ₁, hθ₃⟩ := max_lt_iff.mp hθ₁
  obtain ⟨s, hs⟩ := long_square T hθ₁
  obtain ⟨w₁, hw₁, h₁⟩ := hs s le_rfl
  obtain ⟨w₂, hw₂, h₂⟩ := low_rank T (c := 0.3) (by norm_num)
  refine ⟨min (min w₁ w₂) (1/1000), lt_min (lt_min hw₁ hw₂) (by norm_num), ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop (s+1),
    eventually_absorb 4 0 0 (a := θ') (lt_trans (by norm_num) hθ₃) hθ₂,
    eventually_absorb 4 0 0 (a := 0.3) (b := theta) (by norm_num) (lt_trans (by norm_num) theta_gt),
    eventually_absorb 4 (2*s) s (a := 0.33) (b := theta) (by norm_num)
      (lt_trans (by norm_num) theta_gt)]
    with n h₁ h₂ hn a₁ a₂ a₃ ρ δ hρ hρ' hδ hT
  simp only [le_min_iff] at hρ' hδ
  obtain ⟨⟨r₁, r₂⟩, r₃⟩ := hρ'
  obtain ⟨⟨d₁, d₂⟩, d₃⟩ := hδ
  have hW : Win (1/1000) ρ δ := ⟨hρ, r₃, d₃⟩
  have hl := hW.law (by norm_num)
  have hlaw := Law.weight (ι := Fin n) fun _ => Law.weight (ι := Fin n) fun _ => hl
  let Sh (M : Fin n → Fin n → Fin 3) : Prop := ∃ z, MinRel M z ∧ sz z ≤ s ∧ z ≠ 0 ∧ ¬ Paired z
  have g₁ : mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ) Sh ≤ theta^n / 4 := by
    have h := mass_minRel (m := n) (n := n) hl (c := 0.33) (by norm_num) (by norm_num) s (by omega)
      (fun z => z ≠ 0 ∧ ¬ Paired z) (fun z z' hP hp => by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hP.1
        exact ⟨fun h0 => (hp k hk).1 (by rw [h0]; rfl),
          fun h => hP.2 (h.of_proportional hP.1 hp)⟩)
      (fun z hz hP => (mass_unpaired_le hl r₃ (hW.letter_le (by norm_num)) z hz hP.2).trans
        (by unfold atomMax; norm_num))
    refine h.trans ?_
    have h₃ : ((n:ℝ)^s * (n:ℝ)^s) ≤ ((n:ℝ)+1)^(2*s) := by
      calc _ = (n:ℝ)^(2*s) := by ring
        _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    have h₄ := mul_le_mul_of_nonneg_right h₃ (show (0:ℝ) ≤ 0.33^(n-s) by positivity)
    linarith
  have g₂ : mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
      (fun M => Sh (flip3 M)) ≤ theta^n / 4 := by
    rw [mass_flip3 (m := n) (n := n) (entry3 ρ δ) Sh]; exact g₁
  have g₃ := h₁ ρ δ hρ r₁ d₁ hT
  have g₄ := h₂ ρ δ hρ r₂ d₂ hT
  rw [Nat.sub_zero, pow_zero, mul_one] at a₁ a₂
  have cov := mass_mono hlaw.nonneg (E := fun M => rk M < n ∧ (∀ z, Rel M z → ¬ Paired z) ∧
          ∀ z, Rel (flip3 M) z → ¬ Paired z) (F := fun M => (Sh M ∨ Sh (flip3 M)) ∨
            ((rk M + 1 = n ∧ (∀ z, z ≠ 0 → Rel M z → s < sz z) ∧
              ∀ z, z ≠ 0 → Rel (flip3 M) z → s < sz z) ∨ rk M + 2 ≤ n)) fun M hM => by
    obtain ⟨hrk, hp₁, hp₂⟩ := hM
    have sh (M : Fin n → Fin n → Fin 3) (hp : ∀ z, Rel M z → ¬ Paired z)
        (h : ¬ ∀ z, z ≠ 0 → Rel M z → s < sz z) : Sh M := by
      push Not at h
      obtain ⟨z, hz, hr, hsz⟩ := h
      obtain ⟨z', hz', hle⟩ := exists_minRel hz hr
      exact ⟨z', hz', hle.trans hsz, hz'.1, hp z' hz'.2.1⟩
    by_cases h₁ : ∀ z, z ≠ 0 → Rel M z → s < sz z
    · by_cases h₂ : ∀ z, z ≠ 0 → Rel (flip3 M) z → s < sz z
      · by_cases h₃ : rk M + 1 = n
        · exact Or.inr (Or.inl ⟨h₃, h₁, h₂⟩)
        · exact Or.inr (Or.inr (by omega))
      · exact Or.inl (Or.inr (sh _ hp₂ h₂))
    · exact Or.inl (Or.inl (sh _ hp₁ h₁))
  have u₁ := mass_or_le hlaw.nonneg (fun M => Sh M ∨ Sh (flip3 M)) (fun M =>
            (rk M + 1 = n ∧ (∀ z, z ≠ 0 → Rel M z → s < sz z) ∧
              ∀ z, z ≠ 0 → Rel (flip3 M) z → s < sz z) ∨ rk M + 2 ≤ n)
  have u₂ := mass_or_le hlaw.nonneg Sh (fun M => Sh (flip3 M))
  have u₃ := mass_or_le hlaw.nonneg (fun M : Fin n → Fin n → Fin 3 =>
            rk M + 1 = n ∧ (∀ z, z ≠ 0 → Rel M z → s < sz z) ∧
              ∀ z, z ≠ 0 → Rel (flip3 M) z → s < sz z) (fun M => rk M + 2 ≤ n)
  linarith

end FiniteMath.SecondTerm
end
