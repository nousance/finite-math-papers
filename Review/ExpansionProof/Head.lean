module

public import Review.ExpansionProof.HeadAtom
public import Review.ExpansionProof.HeadRows
public import Review.ExpansionProof.Law

@[expose] public section

/-!
# Bounded dependent heads in pair-free samples

On a fixed row set `I`, only the set of observed restricted columns is needed
to select a relation. This costs at most `2^(3^I.card)` choices, independent of
the number of columns. A fixed relation then tests independent columns.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open scoped Classical

variable {m l : ℕ} {ρ δ : ℝ}

private theorem head_cap_nonneg (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (δ : ℝ) :
    0 ≤ 1 - (1 - 3 * (1/2 + |δ|)^3) * (1-ρ)^3 := by
  have h : (1 - ρ)^3 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ1) (by linarith)
  have h' : 0 ≤ 3 * (1/2 + |δ|)^3 * (1-ρ)^3 :=
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hρ1) _)
  linarith

/-- Finite rectangular version, with no lower bound on either dimension. -/
theorem bounded_head_finite (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (I : Finset (Fin m)) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => pairFree x ∧ ¬independentRows I x) ≤
      (2 : ℝ)^(3^I.card) * (1 - (1 - 3 * (1/2 + |δ|)^3) * (1-ρ)^3)^l := by
  let u := 1 - (1 - 3 * (1/2 + |δ|)^3) * (1-ρ)^3
  let candidate := fun R : Finset (↥I → Fin 3) =>
    ∃ (v : Fin m → ℝ) (S : Finset (Fin m)), S.card = 3 ∧ (∀ i ∈ S, v i ≠ 0) ∧
      ∀ y : Word m, (fun i : ↥I => y i.val) ∈ R → (∑ i, (vector y i : ℝ) * v i) = 0
  let E := fun (R : Finset (↥I → Fin 3)) (x : Sample m l) =>
    (∀ j, (fun i : ↥I => x j i.val) ∈ R) ∧ candidate R
  have hp := pos_nonneg hρ1 hδ
  have hb := neg_nonneg hρ1 hδ
  have hone (R : Finset (↥I → Fin 3)) : prob ρ (pos ρ δ) (neg ρ δ) (E R) ≤ u^l := by
    by_cases h : candidate R
    · obtain ⟨v, S, hS, hv, he⟩ := h
      let P := fun y : Word m => (∑ i, (vector y i : ℝ) * v i) = 0
      refine (prob_mono hρ hp hb (F := fun x => ∀ j, P (x j))
        (fun x hx j => he _ (hx.1 j))).trans ?_
      rw [prob_all_col l P]
      refine pow_le_pow_left₀ ?_ (colMass_three_atom hρ hρ1 hδ v S hS hv 0) l
      refine sum_nonneg fun y _ => ?_
      split
      · exact colMass_nonneg hρ hp hb y
      · exact le_rfl
    · have hfalse : E R = fun _ => False := funext fun x => propext (by simp [E, h])
      rw [hfalse, prob_false]
      exact pow_nonneg (head_cap_nonneg hρ hρ1 δ) l
  calc
    _ ≤ prob ρ (pos ρ δ) (neg ρ δ) (fun x => ∃ R, E R x) :=
      prob_mono hρ hp hb (fun x hx => dependent_head_words I x hx.1 hx.2)
    _ ≤ ∑ R, prob ρ (pos ρ δ) (neg ρ δ) (E R) := prob_exists_le hρ hp hb E
    _ ≤ ∑ _R : Finset (↥I → Fin 3), u^l := sum_le_sum fun R _ => hone R
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, u]

/-- Every base above `3/8` is available by shrinking the density window.
The window is uniform in both the bias budget and the head-size bound. -/
theorem bounded_head_base (c : ℝ) (hc : 3/8 < c) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ T : ℝ, 0 ≤ T → ∀ H : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
      ∀ I : Finset (Fin n), I.card ≤ H →
        prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample n n => pairFree x ∧ ¬independentRows I x) ≤ c^n := by
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := hb0.trans hbc
  let f : ℝ × ℝ → ℝ := fun z => 1 - (1 - 3 * (1/2 + |z.2|)^3) * (1-z.1)^3
  have hf : ContinuousAt f (0, 0) := by unfold f; fun_prop
  have hf0 : f (0, 0) = 3/8 := by norm_num [f]
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.mp hf (b-3/8) (by linarith)
  let r := min (η/2) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hrη : r < η := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨r, hr, ?_⟩
  intro T hT H
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb0.le hc0.le)
    ((div_lt_one hc0).mpr hbc)).const_mul ((2 : ℝ)^(3^H))
  filter_upwards [hlim.eventually_le_const (show (2 : ℝ)^(3^H) * 0 < 1 by simp),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (T / r^2))]
    with n hn hnT
  intro ρ δ hρ hρr hnδ I hI
  have hn0 : 0 < (n : ℝ) := (div_nonneg hT (sq_nonneg r)).trans_lt hnT
  have hδr : |δ| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs]
    exact (mul_le_mul_iff_right₀ hn0).mp
      (hnδ.trans ((div_lt_iff₀ (sq_pos_of_pos hr)).mp hnT).le)
  have hρ1 : ρ ≤ 1 := hρr.trans (hr1.trans (by norm_num))
  have hcap : f (ρ,δ) ≤ b := by
    have hdist : dist (ρ,δ) ((0,0) : ℝ × ℝ) < η := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hρ, max_lt_iff]
      exact ⟨hρr.trans_lt hrη, hδr.trans_lt hrη⟩
    have h := hclose hdist
    rw [hf0, Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  refine (bounded_head_finite hρ hρ1 (hδr.trans hr1) I).trans ?_
  calc
    _ ≤ (2 : ℝ)^(3^H) * b^n := by
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) hI))
        (pow_le_pow_left₀ (head_cap_nonneg hρ hρ1 δ) hcap n)
        (pow_nonneg (head_cap_nonneg hρ hρ1 δ) n) (by positivity)
    _ ≤ c^n := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hc0 n), one_mul] at hn
      exact hn

/-- Uniform strict gap for the dependent branch of the bounded-head split. -/
theorem bounded_head_gap (T : ℝ) (hT : 0 ≤ T) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧ ∀ H : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
      ∀ I : Finset (Fin n), I.card ≤ H →
        prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample n n => pairFree x ∧ ¬independentRows I x) ≤ c^n := by
  obtain ⟨ρ₀, hρ₀, h⟩ := bounded_head_base (7/16) (by norm_num)
  exact ⟨ρ₀, 7/16, hρ₀, by norm_num, by norm_num, h T hT⟩

end FiniteMath.Boundary
end
