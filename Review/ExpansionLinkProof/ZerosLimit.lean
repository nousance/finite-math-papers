module

public import Review.ExpansionLinkProof.ZerosBridge
public import Review.ExpansionProof.LinkWindow

@[expose] public section

/-! # One error base, the opening example and the fair case -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkZeros

open Finset Filter Topology
open scoped Classical Matrix
open NearFair.Profiles (tendsto_choose_div_pow)

theorem errors (L : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ L → ∀ point : Bool,
      |probability ρ δ (Deficient (n := n) point) - (P n ρ δ + T n ρ δ)| ≤ γ^n ∧
      |probability ρ δ (fun A : Board n => Deficient point A ∧ HasPairs A) - P n ρ δ| ≤ γ^n ∧
      |probability ρ δ (fun A : Board n => Deficient point A ∧ HasTriple A) - T n ρ δ| ≤ γ^n ∧
      probability ρ δ (fun A : Board n => Deficient point A ∧ HasPairs A ∧ HasTriple A) ≤ γ^n := by
  obtain ⟨γ, ε, hγ, hγ', hε, h⟩ := FiniteMath.Boundary.Links.Crossover.support_error L
  refine ⟨(γ + 1/4)/2, ε, by linarith, by linarith, hε, ?_⟩
  have hs : γ / ((γ + 1/4)/2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hs).eventually_le_const
    (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [h, hz] with n hn hzn ρ δ h0 hρ hd point
  obtain ⟨h1, h2, h3, h4⟩ := hn ρ δ h0 hρ hd point
  have h3n : 3 * γ^n ≤ ((γ + 1/4)/2)^n := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hzn
    linarith
  have hp : 0 ≤ γ^n := by positivity
  rw [total_eq, joint_eq point _ _ seen_pairs, joint_eq point _ _ seen_triple,
    joint_eq point _ (fun x => FiniteMath.Boundary.Links.Crossover.support 4 x ∧
      FiniteMath.Boundary.Links.Crossover.support 3 x)
      fun x => and_congr (seen_pairs x) (seen_triple x)]
  have hi := FiniteMath.Boundary.Links.Crossover.inclusion (n := n) point ρ δ
    (FiniteMath.Boundary.Links.Crossover.support 3) (FiniteMath.Boundary.Links.Crossover.support 4)
  simp only [and_comm (a := FiniteMath.Boundary.Links.Crossover.support 3 _)] at hi
  rw [triple_term, pairs_term]
  rw [abs_le] at h1 h2 h3 h4
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_⟩ <;> linarith

theorem log_window :
    Tendsto (fun n : ℕ => (n:ℝ) * (Real.log n / n) - Real.log n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem opening (point : Bool) :
    Tendsto (fun n : ℕ =>
      probability (Real.log n / n) 0 (fun A : Board n => Deficient point A ∧ HasTriple A) /
        probability (Real.log n / n) 0 (Deficient (n := n) point)) atTop (𝓝 (4/7)) ∧
    Tendsto (fun n : ℕ =>
      probability (Real.log n / n) 0 (fun A : Board n => Deficient point A ∧ HasPairs A) /
        probability (Real.log n / n) 0 (Deficient (n := n) point)) atTop (𝓝 (3/7)) := by
  have h := FiniteMath.Boundary.Links.Crossover.centered point log_window
    (δ := fun _ => 0) (by simp)
  simp only [total_eq, joint_eq point _ _ seen_pairs, joint_eq point _ _ seen_triple]
  exact h

theorem fair_T (n : ℕ) : (4:ℝ)^n * T n 0 0 = 8 * n.choose 3 := by
  have h : (4:ℝ)^n * (1/4)^n = 1 := by rw [← mul_pow]; norm_num
  have h1 : constantTriple 0 0 = 1/4 := by norm_num [constantTriple]
  have h2 : mixedTriple 0 0 = 1/4 := by norm_num [mixedTriple]
  rw [T, h1, h2]
  linear_combination (8 * (n.choose 3 : ℝ)) * h

theorem fair_P (n : ℕ) : (4:ℝ)^n * P n 0 0 = 24 * n.choose 4 := by
  have h : (4:ℝ)^n * ((1/2)^n)^2 = 1 := by rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]; norm_num
  have h1 : equalPair 0 0 = 1/2 := by norm_num [equalPair]
  have h2 : oppositePair 0 0 = 1/2 := by norm_num [oppositePair]
  rw [P, h1, h2]
  linear_combination (24 * (n.choose 4 : ℝ)) * h

theorem close {f g : ℕ → ℝ} {γ A : ℝ} (hγ : 0 < γ) (hγ' : γ < 1/4)
    (h : ∀ᶠ n : ℕ in atTop, |f n - g n| ≤ γ^n)
    (hg : Tendsto (fun n : ℕ => (4:ℝ)^n * g n / (n:ℝ)^4) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (4:ℝ)^n * f n / (n:ℝ)^4) atTop (𝓝 A) := by
  have hu : Tendsto (fun n : ℕ => (4:ℝ)^n * f n / (n:ℝ)^4 - (4:ℝ)^n * g n / (n:ℝ)^4) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 4 * γ by positivity) (by linarith))
    filter_upwards [h, eventually_ge_atTop 1] with n hn h1
    have hn4 : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast h1)
    rw [Function.comp_apply, ← sub_div, ← mul_sub, abs_div, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 4^n), abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^4), mul_pow]
    exact (div_le_self (by positivity) hn4).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  simpa using hu.add hg

theorem fair (point : Bool) :
    Tendsto (fun n : ℕ =>
      probability 0 0 (fun A : Board n => Deficient point A ∧ HasTriple A) /
        probability 0 0 (Deficient (n := n) point)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      probability 0 0 (fun A : Board n => Deficient point A ∧ HasPairs A) /
        probability 0 0 (Deficient (n := n) point)) atTop (𝓝 1) := by
  obtain ⟨γ, ε, hγ, hγ', hε, h⟩ := errors 0
  have h' := h.mono fun n hn => hn 0 0 le_rfl hε.le (by simp) point
  have hT : Tendsto (fun n : ℕ => (4:ℝ)^n * T n 0 0 / (n:ℝ)^4) atTop (𝓝 0) := by
    have h3 := ((tendsto_choose_div_pow 3).mul tendsto_one_div_atTop_nhds_zero_nat).const_mul 8
    rw [mul_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by positivity
    rw [fair_T]
    field_simp
  have hP : Tendsto (fun n : ℕ => (4:ℝ)^n * P n 0 0 / (n:ℝ)^4) atTop (𝓝 1) := by
    have h4 := (tendsto_choose_div_pow 4).const_mul 24
    rw [show (24:ℝ) * (1 / ((4:ℕ).factorial : ℝ)) = 1 by norm_num [Nat.factorial]] at h4
    refine h4.congr fun n => ?_
    rw [fair_P, mul_div_assoc]
  have hS : Tendsto (fun n : ℕ => (4:ℝ)^n * (P n 0 0 + T n 0 0) / (n:ℝ)^4) atTop (𝓝 1) := by
    have := hP.add hT
    rw [add_zero] at this
    exact this.congr fun n => by ring
  have a := close hγ hγ' (h'.mono fun _ hn => hn.1) hS
  have b := close hγ hγ' (h'.mono fun _ hn => hn.2.1) hP
  have c := close hγ hγ' (h'.mono fun _ hn => hn.2.2.1) hT
  have cancel (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
      (4:ℝ)^n * x / (n:ℝ)^4 / ((4:ℝ)^n * y / (n:ℝ)^4) = x / y := by
    have : (n:ℝ) ≠ 0 := by positivity
    rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (by positivity)]
  constructor
  · have := c.div a one_ne_zero
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact cancel n hn _ _
  · have := b.div a one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact cancel n hn _ _

end FiniteMath.Verification.ExpansionLinkZeros
end
