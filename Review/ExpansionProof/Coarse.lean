module

public import Review.ExpansionProof.CoarsePrescribed
public import Review.ExpansionProof.Compress

@[expose] public section

/-!
# Coarse rank failure and dependence under prescribed independent rows

These results for the actual ternary law use no modular input. The positive
density window is fixed before the number of prescribed rows.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open _root_.NearFair (AugmentedRelation)
open scoped Classical

/-- Uniform rectangular dependence with m+1 random rows and i fixed
independent rows. A fixed deficit bound is chosen after the density window. -/
theorem rectangular_dependence (T c : ℝ) (hT : 0 ≤ T) (hc : 1/2 < c) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/4 ∧
      ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m i : ℕ, m + i < n → n - m ≤ J →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → n * δ ^ 2 ≤ T →
      ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
        prob ρ (pos ρ δ) (neg ρ δ)
          (fun x : Sample (m + 1) n =>
            AugmentedRelation ((mat x).map (Int.castRingHom ℝ)) g) ≤ c ^ n :=
  Coarse.fixed_rows_of_localization localization_target T c hT hc

/-- Dependence at a fixed exponential base above one half, retaining the
mass of any event exposed on a bounded set of rows. -/
theorem prescribed_rank_failure (T c : ℝ) (hT : 0 ≤ T) (hc : 1/2 < c) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ H : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ ^ 2 ≤ T →
      ∀ I : Finset (Fin n), I.card ≤ H → ∀ E : Sample n n → Prop,
      (∀ x y, (∀ j i, i ∈ I → x j i = y j i) → E x → E y) →
      prob ρ (pos ρ δ) (neg ρ δ)
        (fun x => E x ∧ independentRows I x ∧ ¬ full (mat x)) ≤
        prob ρ (pos ρ δ) (neg ρ δ) E * c ^ n := by
  obtain ⟨w, hw, hw', h⟩ := rectangular_dependence T c hT hc
  obtain ⟨N, hN⟩ := Review.ExpansionInput.bias_small T (1/2) (by norm_num)
  refine ⟨w, hw, fun H => ?_⟩
  filter_upwards [h (H + 1), eventually_ge_atTop N, eventually_ge_atTop (H + 1)]
    with n hn hn' hnH
  intro ρ δ hρ hρ' hδ I hI E hE
  have hρ1 : ρ ≤ 1 := by linarith
  have hd := hN n hn' δ hδ
  let m := n - I.card - 1
  have hm : m + 1 + I.card = n := by dsimp [m]; omega
  exact Coarse.conditional_dependence hρ (pos_nonneg hρ1 hd) (neg_nonneg hρ1 hd)
    (pos_neg_sum ρ δ) (pow_nonneg (by linarith : 0 ≤ c) n) I hm E hE
    (hn m I.card (by omega) (by omega) ρ δ hρ hρ' hδ)

/-- Empty prescribed set, retaining any fixed exponential base above one half. -/
theorem rank_failure_base (T c : ℝ) (hc : 1/2 < c) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ j : ℕ in atTop,
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (j : ℝ) * δ ^ 2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample j j => ¬ full (mat x)) ≤ c ^ j := by
  obtain ⟨w, hw, h⟩ := prescribed_rank_failure (max T 0) c (le_max_right _ _) hc
  refine ⟨w, hw, (h 0).mono ?_⟩
  intro j hj ρ δ hρ hρ' hd
  have hb := hj ρ δ hρ hρ' (hd.trans (le_max_left _ _)) ∅ (by simp) (fun _ => True)
    (fun _ _ _ _ => trivial)
  have hi (x : Sample j j) : independentRows ∅ x := by
    apply Fintype.linearIndependent_iff.mpr
    intro _ _ k
    exact False.elim (Finset.notMem_empty _ k.property)
  rw [prob_true (pos_neg_sum ρ δ), one_mul] at hb
  simpa only [hi, true_and] using hb

/-- The square rank estimate for all nested leading squares in §6.
The constants are chosen before the dimension, density and sign bias. -/
theorem coarse_rank_failure (T : ℝ) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → j * δ ^ 2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample j j => ¬ full (mat x)) ≤
        Real.exp (-(c * j)) := by
  obtain ⟨w, hw, h⟩ := rank_failure_base T (3/4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨w, 1/4, hw, by norm_num, N, ?_⟩
  intro j hj ρ δ hρ hρ' hd
  refine (hN j hj ρ δ hρ hρ' hd).trans ?_
  rw [mul_comm, ← mul_neg, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (-(1/4 : ℝ))]) _

end FiniteMath.Boundary
end
