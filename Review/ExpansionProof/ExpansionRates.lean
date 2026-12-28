module

public import Review.ExpansionProof.Law
public import Review.ExpansionProof.SquareRates

@[expose] public section

/-! # Uniform strict exponential bounds for varying entry laws -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Filter
open scoped Classical

/-- An eventual nonnegative polynomial majorant in the common dimension. -/
def PolynomialBound (u : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ t : ℕ in atTop, 0 ≤ u t ∧ u t ≤ C * (t:ℝ)^k

namespace PolynomialBound

variable {u v : ℕ → ℝ}

theorem const {c : ℝ} (hc : 0 ≤ c) : PolynomialBound (fun _ => c) :=
  ⟨c, 0, hc, Eventually.of_forall fun _ => ⟨hc, by simp⟩⟩

theorem mono (hu : PolynomialBound u) (h : ∀ t, 0 ≤ v t ∧ v t ≤ u t) :
    PolynomialBound v := by
  obtain ⟨C, k, hC, hbound⟩ := hu
  refine ⟨C, k, hC, ?_⟩
  filter_upwards [hbound] with t ht
  exact ⟨(h t).1, (h t).2.trans ht.2⟩

theorem mul (hu : PolynomialBound u) (hv : PolynomialBound v) :
    PolynomialBound (fun t => u t * v t) := by
  obtain ⟨C, k, hC, h₁⟩ := hu
  obtain ⟨E, l, hE, h₂⟩ := hv
  refine ⟨C*E, k+l, mul_nonneg hC hE, ?_⟩
  filter_upwards [h₁, h₂] with t hu' hv'
  refine ⟨mul_nonneg hu'.1 hv'.1, ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul hu'.2 hv'.2 hv'.1 (hu'.1.trans hu'.2)

theorem add (hu : PolynomialBound u) (hv : PolynomialBound v) :
    PolynomialBound (fun t => u t + v t) := by
  obtain ⟨C, k, hC, h₁⟩ := hu
  obtain ⟨E, l, hE, h₂⟩ := hv
  refine ⟨C+E, max k l, add_nonneg hC hE, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with t hu' hv' ht
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  refine ⟨add_nonneg hu'.1 hv'.1, ?_⟩
  rw [add_mul]
  exact add_le_add
    (hu'.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (le_max_left _ _)) hC))
    (hv'.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (le_max_right _ _)) hE))

theorem shifted (a k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    PolynomialBound (fun t => C * (((t+a:ℕ):ℝ)+1)^k) := by
  refine ⟨C * 2^k, k, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (a+1)] with t ht
  have he : (a:ℝ)+1 ≤ t := by exact_mod_cast ht
  refine ⟨by positivity, ?_⟩
  rw [Nat.cast_add, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hC

end PolynomialBound

/-- Every law under the specified bias cap eventually has sufficiently
small bias, uniformly over all choices of the zero mass. -/
theorem eventually_bias_le (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, (t:ℝ)*δ^2 ≤ T → |δ| ≤ η := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (T/η^2)]
    with t ht δ hδ
  apply abs_le_of_sq_le_sq _ hη.le
  by_contra! h
  exact ((div_lt_iff₀ (sq_pos_of_pos hη)).mp ht).not_ge
    ((mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg t)).trans hδ)

/-- The same strict exponential rate holds for all sufficiently small zero
masses and every admissible sign bias on the indicated grid. -/
def StrictRate (D : Bool) (B T : ℝ) (f : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ γ η : ℝ, 0 < γ ∧ γ < B ∧ 0 < η ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ η → (t:ℝ)*δ^2 ≤ T →
      (D = true ∨ ρ = 0) → f t ρ δ ≤ γ^t

namespace StrictRate

variable {D : Bool} {B T : ℝ} {f g : ℕ → ℝ → ℝ → ℝ} {u : ℕ → ℝ}

theorem of_poly {c ε : ℝ} (hu : PolynomialBound u) (hc : 0 < c) (hcB : c < B)
    (hε : 0 < ε)
    (h : ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → |δ| ≤ ε →
      0 ≤ pos ρ δ → 0 ≤ neg ρ δ → (t:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
      f t ρ δ ≤ u t * c^t) : StrictRate D B T f := by
  obtain ⟨C, k, _, hpoly⟩ := hu
  obtain ⟨γ, hγ, hγB⟩ := exists_between hcB
  refine ⟨γ, min ε 1, hc.trans hγ, hγB, lt_min hε zero_lt_one, ?_⟩
  filter_upwards [h, hpoly, Square.eventually_poly_mul_pow hc.le hγ C k,
    eventually_bias_le T hε, Square.eventually_bias_small T] with t ht hp he hδ' hδ''
  intro ρ δ hρ hρ' hδ hD
  obtain ⟨hρε, hρ₁⟩ := le_min_iff.mp hρ'
  have hb := hδ'' δ hδ
  refine (ht ρ δ hρ hρε (hδ' δ hδ) (pos_nonneg hρ₁ hb) (neg_nonneg hρ₁ hb) hδ hD).trans ?_
  exact (mul_le_mul_of_nonneg_right hp.2 (pow_nonneg hc.le t)).trans he.le

theorem mono (hf : StrictRate D B T f)
    (hle : ∀ t : ℕ, 0 < t → ∀ ρ δ : ℝ, 0 ≤ ρ → 0 ≤ pos ρ δ → 0 ≤ neg ρ δ →
      (D = true ∨ ρ = 0) → g t ρ δ ≤ f t ρ δ) : StrictRate D B T g := by
  obtain ⟨c, ε, hc, hcB, hε, h⟩ := hf
  refine of_poly (PolynomialBound.const (by norm_num : (0:ℝ) ≤ 1)) hc hcB hε ?_
  filter_upwards [h, eventually_gt_atTop 0] with t ht ht' ρ δ hρ hρε _ hp hn hδ hD
  rw [one_mul]
  exact (hle t ht' ρ δ hρ hp hn hD).trans (ht ρ δ hρ hρε hδ hD)

theorem mul_poly (hf : StrictRate D B T f) (hu : PolynomialBound u) :
    StrictRate D B T (fun t ρ δ => u t * f t ρ δ) := by
  obtain ⟨c, ε, hc, hcB, hε, h⟩ := hf
  refine of_poly hu hc hcB hε ?_
  obtain ⟨_, _, _, hpoly⟩ := hu
  filter_upwards [h, hpoly] with t ht ht' ρ δ hρ hρε _ _ _ hδ hD
  exact mul_le_mul_of_nonneg_left (ht ρ δ hρ hρε hδ hD) ht'.1

theorem add (hf : StrictRate D B T f) (hg : StrictRate D B T g) :
    StrictRate D B T (fun t ρ δ => f t ρ δ + g t ρ δ) := by
  obtain ⟨c, ε, hc, hcB, hε, h⟩ := hf
  obtain ⟨d, η, hd, hdB, hη, h'⟩ := hg
  refine of_poly (PolynomialBound.const (by norm_num : (0:ℝ) ≤ 2))
    (hc.trans_le (le_max_left c d)) (max_lt hcB hdB) (lt_min hε hη) ?_
  filter_upwards [h, h'] with t ht ht' ρ δ hρ hρ' _ _ _ hδ hD
  obtain ⟨hρε, hρη⟩ := le_min_iff.mp hρ'
  rw [two_mul]
  exact add_le_add
    ((ht ρ δ hρ hρε hδ hD).trans (pow_le_pow_left₀ hc.le (le_max_left _ _) _))
    ((ht' ρ δ hρ hρη hδ hD).trans (pow_le_pow_left₀ hd.le (le_max_right _ _) _))

end StrictRate

end FiniteMath.Boundary.Expansion
end
