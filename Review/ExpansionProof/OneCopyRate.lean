module

public import Review.ExpansionProof.OneCopyBlock
public import Review.ExpansionProof.SquareRates

@[expose] public section

/-!
# A uniform rate for a prescribed column

Choose the lower sign mass u after seeing the failure base γ and the
desired lower base c. The sign-only event has base at least 2u > γ.
After requiring b repetitions, the resulting base is at least u^b * 2u.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide.Copy

open Filter
open scoped Topology

variable {t a b s : ℕ} {c u v r p q γ : ℝ}

theorem choose_mass (hγ : γ < 1) (hc : c < (1/2:ℝ)^b) :
    ∃ u : ℝ, 0 < u ∧ u < 1/2 ∧ γ < 2*u ∧ c < u^b * (2*u) := by
  have h₀ : ∀ᶠ x in 𝓝[<] (1/2:ℝ), 0 < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have h₁ : ∀ᶠ x in 𝓝[<] (1/2:ℝ), x < 1/2 := self_mem_nhdsWithin
  have hm : Continuous (fun x : ℝ => 2*x) := continuous_const.mul continuous_id
  have h₂ : ∀ᶠ x in 𝓝[<] (1/2:ℝ), γ < 2*x :=
    (hm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by norm_num; exact hγ)
  have hs := (continuous_pow b).mul hm
  have h₃ : ∀ᶠ x in 𝓝[<] (1/2:ℝ), c < x^b * (2*x) :=
    (hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by norm_num; exact hc)
  exact (h₀.and (h₁.and (h₂.and h₃))).exists

theorem sign_window (T : ℝ) (hu : 0 < u) (hu' : u < 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T → u ≤ pos ρ δ ∧ u ≤ neg ρ δ := by
  let ε := (1/2-u)/2
  have he : 0 < ε := by unfold ε; linarith
  have he' : ε < 1/2 := by unfold ε; linarith
  have hmin : u ≤ (1-ε)*(1/2-ε) := by
    have h : u = 1/2-2*ε := by unfold ε; ring
    rw [h]
    nlinarith [sq_nonneg ε]
  refine ⟨ε, he, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (T / ε^2)]
    with t ht ρ δ _ hr hd
  have hlt := (div_lt_iff₀ (sq_pos_of_pos he)).mp ht
  have hab : |δ| ≤ ε := by
    apply abs_le_of_sq_le_sq _ he.le
    by_contra! h
    exact hlt.not_ge ((mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg t)).trans hd)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab
  constructor
  · exact hmin.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  · exact hmin.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

theorem shift_half (hu : 0 ≤ u) (hv : u < v) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, u^t ≤ v^(t+a) / 2 := by
  have hv₀ := hu.trans_lt hv
  filter_upwards [Square.eventually_poly_mul_pow hu hv ((v^a)⁻¹ * 2) 0] with t ht
  rw [pow_zero, mul_one, mul_assoc, inv_mul_lt_iff₀ (pow_pos hv₀ _)] at ht
  rw [pow_add, le_div_iff₀ (by norm_num), mul_comm, mul_comm (v^t)]
  exact ht.le

theorem retained_lower (hr : 0 ≤ r) (hu : 0 < u) (hp : u ≤ p) (hq : u ≤ q)
    (hsum : r+p+q = 1) (j : Fin t)
    (hf : prob r p q (rowLocal (m := t+a) (l := t) a s) ≤
      (2*u)^(t+a)/2) :
    (2*u)^(t+a)/2 ≤ prob r p q (retained (m := t+a) a s j) := by
  let F := rowLocal (m := t+a) (l := t) a s
  have hp' := hu.le.trans hp
  have hq' := hu.le.trans hq
  have he : prob r p q (fun x : Sample (t+a) t => ∀ i, x j i ≠ 0) ≤
      prob r p q (retained (m := t+a) a s j) + prob r p q F := by
    refine (prob_mono hr hp' hq' ?_).trans (prob_or_le hr hp' hq' _ _)
    intro x hx
    by_cases h : F x
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  rw [sign_probability hsum] at he
  have hw := (pow_le_pow_left₀ (by positivity : 0 ≤ 2*u)
    (show 2*u ≤ p+q by linarith) (t+a)).trans he
  change prob r p q F ≤ _ at hf
  linarith only [hw, hf]

end FiniteMath.Boundary.OneSide.Copy
end
