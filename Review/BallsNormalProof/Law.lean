module

public import Review.BallsNormalProof.Rare

@[expose] public section

/-! # The law of the coordinates -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open scoped Classical ENNReal

variable {S : Type} [Fintype S]

/-- The fraction of fillings with a property of the coordinates. -/
def frac {K : Type} [Fintype K] (p : ℝ) (w : S → ℕ) (U : Set (Free S → ℝ)) : ℝ :=
  (#{f ∈ linesF K w | vec p f ∈ U} : ℝ) / #(linesF K w)

lemma algebra {a e x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 8) (he : e = 1 + a) (x0 : 0 ≤ x) (hx : x ≤ a) :
    e * e ≤ (1 + 8 * a) * (1 - x) := by
  subst he
  nlinarith [mul_pos a0 a0, mul_nonneg a0.le x0]

theorem law (s : ℕ) {η m : ℝ} (η0 : 0 < η) (m0 : 0 ≤ m) (D : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ (S : Type) [Fintype S], Fintype.card S = s → ∀ (K : Type) [Fintype K], k₀ ≤ Fintype.card K → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ w : S → ℕ, (∀ i, |(w i : ℝ) - Fintype.card K * p| ≤ m) → (∀ i, w i ≤ Fintype.card K) →
        (linesF K w).Nonempty → ∀ U : Set (Free S → ℝ), MeasurableSet U →
          frac (K := K) p w U ≤ (1 + ε) * (gauss (Free S)).real
            (Metric.thickening (2 * step (Fintype.card S) η / Real.sqrt (Fintype.card K)) U) +
              M / (Fintype.card K : ℝ) ^ D ∧
          (gauss (Free S)).real U ≤ (1 + ε) * frac (K := K) p w
            (Metric.thickening (2 * step (Fintype.card S) η / Real.sqrt (Fintype.card K)) U) +
              M / (Fintype.card K : ℝ) ^ D := by
  obtain ⟨M1, M10, k₁, k11, h1⟩ := rare s η0 m0 (D + 1)
  obtain ⟨M2, M20, h2⟩ := small_exp 0 (D + 1) (show (0 : ℝ) < 1 / 8 by norm_num)
  set M3 : ℝ := 2 ^ s * (2 * M2) with hM3
  have M30 : 0 ≤ M3 := by positivity
  refine ⟨M1 + M3, by positivity, fun ε hε => ?_⟩
  set a : ℝ := min (1 / 8) (ε / 8) with ha
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 / 8 := min_le_left _ _
  have a2 : 8 * a ≤ ε := by have := min_le_right (1 / 8 : ℝ) (ε / 8); linarith
  obtain ⟨k₂, k21, h3⟩ := sandwich s η0 m0 (show 0 < Real.log (1 + a) from Real.log_pos (by linarith))
  rw [Real.exp_log (by linarith)] at h3
  obtain ⟨k₃, hk₃⟩ := exists_nat_ge ((M1 + M3) / a)
  refine ⟨max k₁ (max k₂ k₃), k11.trans (le_max_left _ _), fun S _ hs K _ hK p p0 p1 w hw hwk hne U hU => ?_⟩
  subst hs
  set k := Fintype.card K with hk
  have b1 : k₁ ≤ k := le_of_max_le_left hK
  have b2 : k₂ ≤ k := le_of_max_le_left (le_of_max_le_right hK)
  have b3 : k₃ ≤ k := le_of_max_le_right (le_of_max_le_right hK)
  have kk : 1 ≤ k := k11.trans b1
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast kk
  have k0 : (0 : ℝ) < k := by linarith
  have N0 : (0 : ℝ) < #(linesF K w) := by exact_mod_cast hne.card_pos
  have rar := h1 S rfl K b1 p p0 p1 w hw hwk
  obtain ⟨ρ, ρ0, sand⟩ := h3 S rfl K b2 p p0 p1 w hw
  rw [← hk] at rar sand
  set δ := 2 * step (Fintype.card S) η / Real.sqrt k
  set γ := (gauss (Free S)).real with hγ
  set β := M1 / (k : ℝ) ^ (D + 1) with hβ
  set τ := M3 / (k : ℝ) ^ (D + 1) with hτ
  have β0 : 0 ≤ β := by positivity
  have τ0 : 0 ≤ τ := by positivity
  have small : ∀ x : ℝ, 0 ≤ x → x / (k : ℝ) ^ (D + 1) ≤ x / k ∧ x / (k : ℝ) ^ (D + 1) ≤ x / (k : ℝ) ^ D := by
    intro x x0
    constructor
    · exact div_le_div_of_nonneg_left x0 k0 (le_self_pow₀ kr (by omega))
    · exact div_le_div_of_nonneg_left x0 (by positivity) (pow_le_pow_right₀ kr (by omega))
  have tot : (M1 + M3) / k ≤ a := by
    have : (k₃ : ℝ) ≤ k := by exact_mod_cast b3
    have := hk₃.trans this
    rw [div_le_iff₀ a0] at this
    rw [div_le_iff₀ k0]; linarith
  have βa : β ≤ a := (small M1 M10).1.trans (le_trans (by gcongr; linarith) tot)
  have τa : τ ≤ a := (small M3 M30).1.trans (le_trans (by gcongr; linarith) tot)
  have cF : (Fintype.card (Free S) : ℝ) ≤ 2 ^ Fintype.card S := by
    have := Fintype.card_subtype_le (fun A : Finset S => 2 ≤ #A)
    rw [Fintype.card_finset] at this; exact_mod_cast this
  -- the box
  set box : Set (Free S → ℝ) := {x | ∀ A, |x A| ≤ rad k / 2} with hbox
  have gt : γ boxᶜ ≤ τ := by
    have e : boxᶜ = {x : Free S → ℝ | ∃ A, rad k / 2 < |x A|} := by ext x; simp [hbox]
    rw [e]
    refine (gauss_tail (F := Free S) (rad k / 2) (by unfold rad; positivity)).trans ?_
    have h4 := h2 k kk
    rw [pow_zero, one_mul] at h4
    have e2 : -((rad k / 2) ^ 2 / 2) = -(1 / 8 * rad k ^ 2) := by ring
    rw [e2]
    calc _ ≤ 2 ^ Fintype.card S * (2 * (M2 / k ^ (D + 1))) := by gcongr
      _ = _ := by rw [hτ, hM3]; ring
  have cut : ∀ V : Set (Free S → ℝ), γ V ≤ τ + γ (V ∩ box) := by
    intro V
    have : V ⊆ boxᶜ ∪ (V ∩ box) := by
      intro x hx
      by_cases hb : x ∈ box
      · exact Or.inr ⟨hx, hb⟩
      · exact Or.inl hb
    calc γ V ≤ γ (boxᶜ ∪ (V ∩ box)) := measureReal_mono this (measure_ne_top _ _)
      _ ≤ γ boxᶜ + γ (V ∩ box) := measureReal_union_le _ _
      _ ≤ _ := by linarith
  -- counts
  have frU : ∀ V : Set (Free S → ℝ), (#{f ∈ linesF K w | vec p f ∈ V} : ℝ) = frac (K := K) p w V * #(linesF K w) := by
    intro V; unfold frac; field_simp
  have fr0 : ∀ V : Set (Free S → ℝ), 0 ≤ frac (K := K) p w V := fun V => by unfold frac; positivity
  have fr1 : ∀ V : Set (Free S → ℝ), frac (K := K) p w V ≤ 1 := fun V => by
    unfold frac; exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (filter_subset _ _)) N0.le
  have g0 : ∀ V : Set (Free S → ℝ), 0 ≤ γ V := fun V => measureReal_nonneg
  have g1 : ∀ V : Set (Free S → ℝ), γ V ≤ 1 := fun V => measureReal_le_one
  set r := ρ / #(linesF K w) with hr
  have r0 : 0 < r := by positivity
  have hrN : ρ = r * #(linesF K w) := by rw [hr]; field_simp
  have up : ∀ V : Set (Free S → ℝ), MeasurableSet V →
      frac (K := K) p w V ≤ β + r * ((1 + a) * γ (Metric.thickening δ V)) := by
    intro V hV
    have h4 := (sand V hV).1
    have h5 : #{f ∈ linesF K w | vec p f ∈ V} ≤ #{f ∈ linesF K w | ¬ ∀ A, |vec p f A| ≤ rad k} +
        #{f ∈ linesF K w | (∀ A, |vec p f A| ≤ rad k) ∧ vec p f ∈ V} := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro f hf
      obtain ⟨f1, f2⟩ := mem_filter.1 hf
      by_cases h6 : ∀ A, |vec p f A| ≤ rad k
      · exact mem_union_right _ (mem_filter.2 ⟨f1, h6, f2⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨f1, h6⟩)
    have h6 : (#{f ∈ linesF K w | vec p f ∈ V} : ℝ) ≤ #{f ∈ linesF K w | ¬ ∀ A, |vec p f A| ≤ rad k} +
        #{f ∈ linesF K w | (∀ A, |vec p f A| ≤ rad k) ∧ vec p f ∈ V} := by exact_mod_cast h5
    rw [frU, hrN] at *
    refine le_of_mul_le_mul_right ?_ N0
    linarith
  have down : ∀ V : Set (Free S → ℝ), MeasurableSet V →
      r * γ (V ∩ box) ≤ (1 + a) * frac (K := K) p w (Metric.thickening δ V) := by
    intro V hV
    have h4 := (sand V hV).2
    rw [frU, hrN] at h4
    refine le_of_mul_le_mul_right ?_ N0
    linarith
  have n1 := up Set.univ MeasurableSet.univ
  have n2 := down Set.univ MeasurableSet.univ
  have n3 := cut Set.univ
  have e1 : frac (K := K) p w Set.univ = 1 := by unfold frac; simp only [Set.mem_univ, filter_true]; exact div_self N0.ne'
  have e2 : γ Set.univ = 1 := by simp [hγ]
  rw [e1] at n1
  rw [e2] at n3
  have r1 : 1 - β ≤ r * (1 + a) := by
    have : r * ((1 + a) * γ (Metric.thickening δ Set.univ)) ≤ r * ((1 + a) * 1) := by gcongr; exact g1 _
    linarith
  have r2 : r * (1 - τ) ≤ 1 + a := by
    have h5 : r * (1 - τ) ≤ r * γ (Set.univ ∩ box) := by gcongr; linarith
    have h6 : (1 + a) * frac (K := K) p w (Metric.thickening δ Set.univ) ≤ (1 + a) * 1 := by gcongr; exact fr1 _
    linarith
  have t1 : 0 < 1 - τ := by linarith
  have t2 : 0 < 1 - β := by linarith
  have al1 := algebra a0 a1 rfl τ0 τa
  have al2 := algebra a0 a1 rfl β0 βa
  have fin : ∀ x : ℝ, 0 ≤ x → x ≤ M1 + M3 → x / (k : ℝ) ^ (D + 1) ≤ (M1 + M3) / k ^ D := fun x x0 hx =>
    (small x x0).2.trans (by gcongr)
  constructor
  · have h5 := up U hU
    have h6 : r * (1 + a) ≤ 1 + 8 * a := by
      refine le_of_mul_le_mul_right ?_ t1
      calc r * (1 + a) * (1 - τ) = (1 + a) * (r * (1 - τ)) := by ring
        _ ≤ (1 + a) * (1 + a) := by gcongr
        _ ≤ _ := al1
    have h7 : r * ((1 + a) * γ (Metric.thickening δ U)) ≤ (1 + ε) * γ (Metric.thickening δ U) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (g0 _)
    have := fin M1 M10 (by linarith)
    linarith
  · have h5 := down U hU
    have h6 : (1 - β) * γ (U ∩ box) ≤ (1 + a) * (1 + a) * frac (K := K) p w (Metric.thickening δ U) := by
      calc _ ≤ r * (1 + a) * γ (U ∩ box) := by gcongr
        _ = (1 + a) * (r * γ (U ∩ box)) := by ring
        _ ≤ (1 + a) * ((1 + a) * frac (K := K) p w (Metric.thickening δ U)) := by gcongr
        _ = _ := by ring
    have h7 : γ (U ∩ box) ≤ (1 + ε) * frac (K := K) p w (Metric.thickening δ U) := by
      refine le_of_mul_le_mul_left ?_ t2
      calc _ ≤ (1 + a) * (1 + a) * frac (K := K) p w (Metric.thickening δ U) := h6
        _ ≤ (1 + 8 * a) * (1 - β) * frac (K := K) p w (Metric.thickening δ U) := by gcongr; exact fr0 _
        _ ≤ (1 + ε) * (1 - β) * frac (K := K) p w (Metric.thickening δ U) := by gcongr; exact fr0 _
        _ = _ := by ring
    have h8 := cut U
    have := fin M3 M30 (by linarith)
    linarith

end BallsNormal
