module

public import Review.ExpansionProof.Profile
public import Review.ExpansionProof.GainOrientationSigma

@[expose] public section

/-! # An oscillating bias prevents a limit at the last center

Some space of the smallest support has positive total correlation. Its amplitude is
unbounded in the bias parameter, so two values of the parameter have different limits. -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Filter Real Topology Core Expansion Expansion.Correction Expansion.Profile
open scoped Classical

/-- One block of size m, all signs equal. -/
def oneBlock (m : ℕ) (hm : 0 < m) : SignedCopy m 1 where
  block _ := 0
  rep _ := ⟨0, hm⟩
  orient _ := true
  block_rep _ := (Subsingleton.elim _ _)
  orient_rep _ := rfl

theorem oneBlock_size (m : ℕ) (hm : 0 < m) (j : Fin 1) : (oneBlock m hm).size j = m := by
  rw [← SignedCopy.card_labels]
  have : (oneBlock m hm).labels j = univ := by
    ext i
    simp only [SignedCopy.mem_labels, mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [this, card_univ, Fintype.card_fin]

theorem exists_positive (d : ℕ) (hd : 0 < d) :
    ∃ V ∈ Expansion.Window.markedAt (d+2) d (d+2), 0 < sigma V := by
  let C := oneBlock (d+2) (by omega)
  have hW : C.space ∈ copies (d+2) d := mem_copies.mpr ⟨1, C, by omega, rfl⟩
  have hn : 0 < (C.extra.filter fun V => gain V = 2).card := by
    rw [C.card_maximal, Marked.directions]
    refine Nat.add_pos_left ?_ _
    refine sum_pos (fun j _ => ?_) ⟨0, mem_univ _⟩
    rw [oneBlock_size]
    have : 1 < 2 ^ (d+2-2) := Nat.one_lt_two_pow (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨V, hV⟩ := card_pos.mp hn
  obtain ⟨he, hg⟩ := mem_filter.mp hV
  have he' : V ∈ extra C.space := by rwa [extra_copy]
  refine ⟨V, Expansion.Window.markedAt_iff.mpr ⟨C.space, hW, mem_filter.mpr ⟨he', hg⟩, ?_⟩, ?_⟩
  · have h : active C.space = univ := by
      refine eq_univ_of_forall fun i => C.active_copy_iff.mpr ?_
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, Subsingleton.elim _ _, hj⟩
    rw [h, card_univ, Fintype.card_fin]
  · have h : ∀ b : Fin 1, (∑ i ∈ C.labels b, sign (C.orient i)) = (d:ℝ)+2 := by
      intro b
      have h₁ : ∀ i ∈ C.labels b, sign (C.orient i) = 1 := fun i _ => rfl
      rw [sum_congr rfl h₁, sum_const, C.card_labels, oneBlock_size]
      simp
    rw [C.extra_sigma he]
    simp only [h, oneBlock_size, C, univ_unique, sum_const, card_singleton, one_smul]
    push_cast
    nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]

/-- The limit of the normalized remainder at the last center. -/
private def level (d : ℕ) (ξ : ℝ) : ℝ := poly (pieceCoeff ξ) d 1

private theorem level_pos {d : ℕ} (hd : 0 < d) (ξ : ℝ) : 0 < level d ξ :=
  poly_pos (fun _ hs => pieceCoeff_pos hd hs ξ) one_pos

private theorem level_ne {d : ℕ} (hd : 0 < d) : ∃ ξ : ℝ, 0 < ξ ∧ level d 0 < level d ξ := by
  obtain ⟨V, hV, hs⟩ := exists_positive d hd
  have hf : (0:ℝ) < (d+2).factorial := by positivity
  let t := level d 0 * (d+2).factorial
  have ht : 0 < t := mul_pos (level_pos hd 0) hf
  refine ⟨t / sigma V, by positivity, ?_⟩
  have h₁ : level d 0 < exp t / (d+2).factorial := by
    rw [lt_div_iff₀ hf]
    exact (lt_add_one _).trans_le (add_one_le_exp t)
  refine h₁.trans_le ?_
  have h₂ : exp t / (d+2).factorial ≤ pieceCoeff (t / sigma V) d (d+2) := by
    unfold pieceCoeff tilted
    gcongr
    have he : exp t = exp (sigma V * (t / sigma V)) := by rw [mul_div_cancel₀ _ hs.ne']
    rw [he]
    exact single_le_sum (f := fun U => exp (sigma U * (t / sigma V)))
      (fun _ _ => (exp_pos _).le) hV
  refine h₂.trans ?_
  have h₃ := single_le_sum (f := fun s => pieceCoeff (t / sigma V) d s * 1^s)
    (fun s hs => (mul_nonneg (pieceCoeff_pos hd hs _).le (by simp))) (bottom_mem d)
  simpa [level, poly] using h₃

private def bias (ξ : ℝ) (n : ℕ) : ℝ := √(ξ / n)

private theorem bias_sq {ξ : ℝ} (hξ : 0 ≤ ξ) {n : ℕ} (hn : 0 < n) : (n:ℝ) * bias ξ n^2 = ξ := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  rw [bias, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ this.ne']

private def ratio (tail : Bool) (d j : ℕ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  remainder tail d j (fun n => log n / n) δ n / (cutoff d ^ n * (n:ℝ)^2)

private theorem ratio_limit {d j : ℕ} (hd : 0 < d) (hj : 2 ≤ d+j) (tail : Bool) {ξ : ℝ}
    (hξ : 0 ≤ ξ) : Tendsto (ratio tail d j (bias ξ)) atTop (𝓝 (level d ξ)) := by
  have h := rank_last (y := 0) (ξ := ξ) (ρ := fun n => log n / n) (δ := bias ξ) hd hj tail
    (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)
  · rw [mul_zero, exp_zero, one_mul, neg_zero, exp_zero] at h
    exact h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [expectedZeros, mul_div_cancel₀ _ this, sub_self]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (bias_sq hξ hn).symm

theorem oscillating (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) (tail : Bool) :
    ∃ δ : ℕ → ℝ, (∃ T : ℝ, ∀ n : ℕ, (n:ℝ) * δ n^2 ≤ T) ∧
      let Q : ℕ → ℝ := fun n =>
        remainder tail d j (fun n => log n / n) δ n / (cutoff d ^ n * (n:ℝ)^2)
      (∃ a b : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ Q n ∧ Q n ≤ b) ∧
      ¬ ∃ q : ℝ, Tendsto Q atTop (𝓝 q) := by
  obtain ⟨ξ, hξ, hlt⟩ := level_ne hd
  let δ : ℕ → ℝ := fun n => if Even n then bias 0 n else bias ξ n
  have h₀ := ratio_limit hd hj tail (le_refl 0)
  have h₁ := ratio_limit hd hj tail hξ.le
  have hp := level_pos hd 0
  have he (n : ℕ) (hn : Even n) : ratio tail d j δ n = ratio tail d j (bias 0) n := by
    simp only [ratio, remainder, δ, hn, ite_true]
  have ho (n : ℕ) (hn : ¬ Even n) : ratio tail d j δ n = ratio tail d j (bias ξ) n := by
    simp only [ratio, remainder, δ, hn, ite_false]
  refine ⟨δ, ⟨ξ, fun n => ?_⟩, ⟨level d 0 / 2, level d ξ + 1, half_pos hp, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hξ.le
    · dsimp only [δ]
      split
      · rw [bias_sq le_rfl hn]; exact hξ.le
      · rw [bias_sq hξ.le hn]
  · filter_upwards [h₀.eventually (Ioo_mem_nhds (by linarith : level d 0 / 2 < level d 0)
      (by linarith : level d 0 < level d ξ + 1)),
      h₁.eventually (Ioo_mem_nhds (by linarith : level d 0 / 2 < level d ξ)
      (by linarith : level d ξ < level d ξ + 1))] with n ha hb
    change level d 0 / 2 ≤ ratio tail d j δ n ∧ ratio tail d j δ n ≤ level d ξ + 1
    by_cases hn : Even n
    · rw [he n hn]; exact ⟨ha.1.le, ha.2.le⟩
    · rw [ho n hn]; exact ⟨hb.1.le, hb.2.le⟩
  · rintro ⟨q, hq⟩
    change Tendsto (ratio tail d j δ) atTop (𝓝 q) at hq
    have t₀ : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have t₁ : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have e₀ := tendsto_nhds_unique ((h₀.comp t₀).congr fun n =>
      (he (2*n) (even_two_mul n)).symm) (hq.comp t₀)
    have e₁ := tendsto_nhds_unique ((h₁.comp t₁).congr fun n =>
      (ho (2*n+1) (by simp)).symm) (hq.comp t₁)
    linarith

end FiniteMath.Boundary.Explicit
end
