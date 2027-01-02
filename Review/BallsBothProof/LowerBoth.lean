module

public import Review.BallsBothProof.GoodEnv

@[expose] public section

/-! The lower bound for both orientations. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology MeasureTheory
open scoped Classical

variable {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G}

lemma ew_tilt (X₀ : Table n) (F H : Table n → ℝ) : ew ρ d X₀ (tiltBy ρ d X₀ F) H = (∑ X ∈ env ρ d X₀, F X * H X) / ∑ X ∈ env ρ d X₀, F X := by
  unfold ew tiltBy; rw [sum_div]; exact sum_congr rfl fun X _ => by ring

lemma avg_env {p : ℝ} {f : ℕ → ℝ} {X₀ X : Table n} (hX : X ∈ env ρ d X₀) (I : Idx n h) : avgOf h p f ρ X I = avgOf h p f ρ X₀ I := by
  have s := (mem_filter.1 hX).2
  exact (BallsGroup.M_env (ρ := ρ) (X := X₀) (Y := X) ⟨s.1, s.2⟩ I.1).symm

lemma prEnv_le (E : Table n → Prop) (X₀ : Table n) : prEnv ρ d X₀ E ≤ 1 := by
  unfold prEnv
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

set_option maxHeartbeats 800000 in
/-- The estimates of one side for a tilt F that comes from the other side. -/
theorem side_step {F : Table n → ℝ} {p Λ w R a s c δ β L' θ : ℝ} {f : ℕ → ℝ} (hρ : ∀ i, ρ i ≠ none) (hw : 0 ≤ w) (hR : 0 < R) (hΛ : 0 ≤ Λ) (hL : 0 < L') (c0 : 0 ≤ c)
    (F0 : ∀ X, 0 < F X) (F1 : ∀ X, F X ≤ 1) (freq Vi : Table n → Prop) (hVi : ∀ X, Vi X ↔ ∃ I : Idx n h, a + R ≤ BallsGroup.W h p f X I) (hδ : 0 < δ) (hc : (1 + 32 * δ) * (1 + δ) ≤ c) (hθ : 0 ≤ θ) (hθ1 : 2 * Real.exp (-w) * Fintype.card (Idx n h) ≤ θ)
    (hA : ∀ X₀ ∈ tables n d, Admissible ρ d X₀ (tiltBy ρ d X₀ F) (2 * h) δ β)
    (hgood : ∀ X₀ ∈ tables n d, freq X₀ → largest h p f ρ X₀ ≤ 2 * L' → Rare ρ d X₀ (groupsOf (h := h) ρ) (fun I X => a < BallsGroup.W h p f X I) (2 * h) δ β ∧
      |∑ I : Idx n h, prEnv ρ d X₀ (fun X => a < BallsGroup.W h p f X I) - guess h p f ρ s a X₀| ≤ δ * guess h p f ρ s a X₀) :
    let g := damp h p f ρ Λ L'
    let j := fun X => Real.exp (-(c * guess h p f ρ s a X))
    let q := fun X => Real.exp (-penalty h Λ w R a (BallsGroup.W h p f X))
    ∑ X ∈ tables n d, F X * (g X * j X) ≤ ∑ X ∈ tables n d, F X * (g X * q X) + (Real.exp (-(10 * Λ)) * #(tables n d) + cnt (tables n d) fun X => ¬ freq X) ∧
      ∑ X ∈ tables n d, F X * (g X * if Vi X then q X else 0) ≤ θ * ∑ X ∈ tables n d, F X * (g X * q X) + (Real.exp (-(10 * Λ)) * #(tables n d) + cnt (tables n d) fun X => ¬ freq X) := by
  intro g j q
  have G0 : ∀ X, 0 ≤ guess h p f ρ s a X := fun X => sum_nonneg fun I _ => by unfold BallsGumbel.Q; positivity
  have q1 : ∀ X, q X ≤ 1 := fun X => by
    simp only [q]; rw [Real.exp_le_one_iff]; linarith [penalty_nonneg (h := h) (R := R) (a := a) hΛ hw (BallsGroup.W h p f X)]
  have core : ∀ X₀ ∈ tables n d, freq X₀ → largest h p f ρ X₀ ≤ 2 * L' →
      j X₀ * ∑ X ∈ env ρ d X₀, F X ≤ ∑ X ∈ env ρ d X₀, F X * q X ∧
      ∑ X ∈ env ρ d X₀, F X * (if Vi X then q X else 0) ≤ θ * ∑ X ∈ env ρ d X₀, F X * q X + Real.exp (-(10 * Λ)) * ∑ X ∈ env ρ d X₀, F X := by
    intro X₀ h₀ fr gd
    obtain ⟨ra, cl⟩ := hgood X₀ h₀ fr gd
    have Z : 0 < ∑ X ∈ env ρ d X₀, F X := sum_pos (fun Y _ => F0 Y) ⟨X₀, env_self h₀⟩
    have sb := side_bounds (Λ := Λ) hρ hw hR (BallsGroup.W h p f) (fun I X Y h => W_rows I X Y h) (hA X₀ h₀) ra
    obtain ⟨s1, s2⟩ := sb
    have s2 := le_trans (le_of_eq (show ew ρ d X₀ (tiltBy ρ d X₀ F) (fun X => if Vi X then q X else 0) = _ from by
      unfold ew
      refine sum_congr rfl fun X _ => ?_
      beta_reduce
      by_cases b : Vi X
      · rw [ite_eq_left b, ite_eq_left ((hVi X).1 b)]
      · rw [ite_eq_right b, ite_eq_right fun h => b ((hVi X).2 h)])) s2
    rw [ew_tilt] at s1
    rw [ew_tilt, ew_tilt] at s2
    have U1 := (abs_le.1 cl).2
    have U0 : 0 ≤ ∑ I : Idx n h, prEnv ρ d X₀ (fun X => a < BallsGroup.W h p f X I) := sum_nonneg fun _ _ => prEnv_nonneg _
    have U2 : ∑ I : Idx n h, prEnv ρ d X₀ (fun X => a < BallsGroup.W h p f X I) ≤ Fintype.card (Idx n h) := by
      calc _ ≤ ∑ _I : Idx n h, (1 : ℝ) := sum_le_sum fun I _ => prEnv_le _ X₀
        _ = _ := by simp
    have Sq : 0 ≤ ∑ X ∈ env ρ d X₀, F X * q X := sum_nonneg fun X _ => mul_nonneg (F0 X).le (Real.exp_pos _).le
    constructor
    · rw [← le_div_iff₀ Z]
      refine le_trans ?_ s1
      simp only [j]; rw [Real.exp_le_exp, neg_le_neg_iff]
      have := G0 X₀
      calc _ ≤ (1 + 32 * δ) * ((1 + δ) * guess h p f ρ s a X₀) := by gcongr; linarith
        _ = ((1 + 32 * δ) * (1 + δ)) * guess h p f ρ s a X₀ := by ring
        _ ≤ _ := by gcongr
    · have s3 : (∑ X ∈ env ρ d X₀, F X * (if Vi X then q X else 0)) / ∑ X ∈ env ρ d X₀, F X ≤ θ * ((∑ X ∈ env ρ d X₀, F X * q X) / ∑ X ∈ env ρ d X₀, F X) + Real.exp (-(10 * Λ)) := by
        refine s2.trans ?_
        have : 2 * Real.exp (-w) * (∑ I : Idx n h, prEnv ρ d X₀ (fun X => a < BallsGroup.W h p f X I)) ≤ θ := le_trans (by gcongr) hθ1
        have := mul_le_mul_of_nonneg_right this (div_nonneg Sq Z.le)
        linarith
      rw [div_le_iff₀ Z, add_mul, mul_assoc, div_mul_cancel₀ _ Z.ne'] at s3
      exact s3
  have lE : ∀ X₀ ∈ tables n d, ∀ X ∈ env ρ d X₀, largest h p f ρ X = largest h p f ρ X₀ := fun X₀ _ X hX => by
    unfold largest; exact iSup_congr fun I => by rw [avg_env hX]
  refine one_side (ρ := ρ) (fun X => largest h p f ρ X ≤ 2 * L') freq (Real.exp_pos _).le hθ F0 F1 (fun X => (Real.exp_pos _).le) (fun X => ?_) (fun X => (Real.exp_pos _).le) (fun X => ?_)
    (fun X => (Real.exp_pos _).le) q1 (fun X₀ h₀ X hX => ?_) (fun X₀ h₀ X hX => ?_) (fun X₀ h₀ fr gd => ?_) (fun X₀ h₀ fr gd => (core X₀ h₀ fr gd).1) (fun X₀ h₀ fr gd => (core X₀ h₀ fr gd).2)
  · simp only [g, damp]; rw [Real.exp_le_one_iff]
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 10 by norm_num) hΛ) (clip_nonneg (largest h p f ρ X / L' - 1)); linarith
  · simp only [j]; rw [Real.exp_le_one_iff]; linarith [mul_nonneg c0 (G0 X)]
  · simp only [g, damp]; rw [lE X₀ h₀ X hX]
  · simp only [j, guess]; congr 3; exact sum_congr rfl fun I _ => by rw [avg_env hX]
  · push Not at gd
    simp only [g, damp]
    have : 1 ≤ largest h p f ρ X₀ / L' - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hL]; linarith
    have e : clip (largest h p f ρ X₀ / L' - 1) = 1 := by unfold clip; rw [max_eq_right (by linarith), min_eq_left this]
    rw [e, mul_one]

end BallsRows
