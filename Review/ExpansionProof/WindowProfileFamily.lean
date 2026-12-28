module

public import Review.ExpansionProof.WindowDefs
public import Review.ExpansionProof.BiasWindow
public import Review.ExpansionProof.CorrectionLimits

@[expose] public section

/-! # Contributions on a fixed number of active labels

A uniform estimate on each individual space suffices to sum over all
placements. Working with asymptotic equivalence before dividing handles
empty families, in particular the large family when d = 1.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Filter Real Topology Asymptotics Core Correction
open scoped Classical

variable {d j s a : ℕ} {ρ : ℕ → ℝ} {L g : ℝ}

/-- Addition for finitely many asymptotic equivalents with nonnegative targets. -/
theorem equivalent_sum {α : Type*} (S : Finset α) (f h : α → ℕ → ℝ)
    (hh : ∀ i ∈ S, ∀ n, 0 ≤ h i n) (he : ∀ i ∈ S, f i ~[atTop] h i) :
    (fun n => ∑ i ∈ S, f i n) ~[atTop] (fun n => ∑ i ∈ S, h i n) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact IsEquivalent.refl
  | @insert i S hi ih =>
    have hS : ∀ k ∈ S, ∀ n, 0 ≤ h k n :=
      fun k hk => hh k (mem_insert_of_mem hk)
    have hsum := ih hS (fun k hk => he k (mem_insert_of_mem hk))
    simp only [sum_insert hi]
    exact IsEquivalent.add_add_of_nonneg (hh i (mem_insert_self ..))
      (fun n => sum_nonneg (fun k hk => hS k hk n)) (he i (mem_insert_self ..)) hsum

private theorem placement (s j : ℕ) :
    (fun n : ℕ => ((n-j).choose s : ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)^s / s.factorial) := by
  have ht := (shifted (Partition.leading_choose s) j).mul_const (s.factorial:ℝ)
  rw [div_mul_cancel₀ _ (by positivity : (s.factorial:ℝ) ≠ 0)] at ht
  apply isEquivalent_of_tendsto_one
  refine ht.congr' (.of_forall fun n => ?_)
  rw [Pi.div_apply, div_div_eq_mul_div, div_mul_eq_mul_div]

private theorem power_sum
    (F : ∀ n : ℕ, Finset (Space (n-j)))
    (hF : ∀ n, ∀ V ∈ F n, fair V = cutoff d ∧ (active V).card = s ∧ gain V = g)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => ∑ V ∈ F n, power n (ρ n) 0 V) ~[atTop]
      (fun n => (F n).card * (cutoff d ^ n * exp ((g - s) * (n * ρ n)))) := by
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  filter_upwards [hr, hw, bias_power_uniform s 0 L ε hε] with n hn hl hu
  let y := cutoff d ^ n * exp ((g - s) * (n * ρ n))
  have hb : 0 < cutoff d := by unfold cutoff; positivity
  have hy : 0 < y := mul_pos (pow_pos hb n) (exp_pos _)
  change ‖(∑ V ∈ F n, power n (ρ n) 0 V) - (F n).card * y‖ ≤ ε * ‖(F n).card * y‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (F n).card * y),
    show ((F n).card:ℝ) * y = ∑ _ ∈ F n, y by rw [sum_const, nsmul_eq_mul],
    ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro V hV
  obtain ⟨hf, hs, hg⟩ := hF n V hV
  have he : |power n (ρ n) 0 V / y - 1| ≤ ε := by
    have h := hu V hs.le (by rw [hf]; exact hb) (ρ n) 0 hn hl (by simp)
    simpa only [power, y, biasExponent, hf, hg, hs, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] using h
  rw [div_sub_one hy.ne', abs_div, abs_of_pos hy, div_le_iff₀ hy] at he
  exact he

/-- A family with a prescribed support size, gain and count on that support. -/
theorem family_profile
    (F : ∀ n : ℕ, Finset (Space (n-j)))
    (hF : ∀ n, ∀ V ∈ F n, fair V = cutoff d ∧ (active V).card = s ∧ gain V = g)
    (hC : ∀ n, (F n).card = (n-j).choose s * a)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ L*log n) :
    (fun n => (∑ V ∈ F n, power n (ρ n) 0 V) / cutoff d ^ n) ~[atTop]
      (fun n => (a:ℝ) / s.factorial * Profile.x n (n * ρ n) ^ s * exp (g * (n * ρ n))) := by
  have h := power_sum F hF hr hw
  simp only [hC, Nat.cast_mul] at h
  have h' := ((placement s j).mul (IsEquivalent.refl (u := fun _ => (a:ℝ)))).mul
    (IsEquivalent.refl (u := fun n : ℕ => cutoff d ^ n * exp ((g - s) * (n * ρ n))))
  have ht := (h.trans h').div (IsEquivalent.refl (u := fun n : ℕ => cutoff d ^ n))
  refine ht.congr_right (.of_forall fun n => ?_)
  have hb : 0 < cutoff d := by unfold cutoff; positivity
  simp only [Pi.div_apply, Pi.mul_apply, Profile.x, mul_pow, ← exp_natCast_mul]
  rw [show (g - s) * (n * ρ n) = (s:ℝ) * -(n * ρ n) + g * (n * ρ n) by ring,
    exp_add]
  field_simp

end FiniteMath.Boundary.Expansion.Window
end
