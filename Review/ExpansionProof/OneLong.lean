module

public import Review.ExpansionProof.OneLongFinite
public import Review.ExpansionProof.PrescribedProjection
public import Review.ExpansionProof.PrescribedRates

@[expose] public section

/-!
# One-sided estimate for the joint rank and long-relation event

The exceptional base and hence the support cutoff are fixed before the
slack in the fresh-column bound. On the retained block (10.1) is applied
with the zero target. No short relations need to be excluded.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter

private theorem eventually_cost {b : ℕ} {β c : ℝ}
    (hβ : 1/2 < β) (hc : β^b < c) :
    ∀ᶠ t : ℕ in atTop, (Nat.choose (t+b) t : ℝ) *
      (((1/2 : ℝ)^b)^t + (β^t)^((t+b)-t)) ≤ c^t := by
  have hβ₀ : 0 < β := by linarith
  filter_upwards [eventually_ge_atTop b,
    Square.eventually_poly_mul_pow (by positivity) hc (2 * 2^b) b] with t ht h
  have hcount : (Nat.choose (t+b) t : ℝ) ≤ (2*(t : ℝ))^b := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.choose_le_pow (t+b) b).trans (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.add_sub_cancel_left, ← pow_mul β t b, Nat.mul_comm t b, pow_mul]
  have he := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hβ.le b) t
  calc
    _ ≤ (2*(t : ℝ))^b * ((β^b)^t + (β^b)^t) := by gcongr
    _ = 2 * 2^b * (t : ℝ)^b * (β^b)^t := by rw [mul_pow]; ring
    _ ≤ _ := h.le

/-- With t+a random rows and t+b random columns the probability of rank
at most t together with a long left relation has upper base at most
(1/2)^b. The same cutoff works at every larger exponential base. -/
theorem long_tail (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) (hT : 0 ≤ T) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ c : ℝ, (1/2 : ℝ)^b < c →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (longEvent (m := t+a) (l := t+b) t s) ≤ c^t := by
  obtain ⟨s, hs, h⟩ := Prescribed.uniform_atoms hT (by positivity : 0 < (1/2 : ℝ)^b)
    (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hb)).le
  refine ⟨s, hs, ?_⟩
  intro c hc
  obtain ⟨β, hβ, hβ', hβc⟩ := Prescribed.exists_atom_base hc
  obtain ⟨ε, hε, hε', hatom⟩ := h β hβ hβ'
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hatom a, Square.eventually_bias_small T, eventually_cost hβ hβc]
    with t ht hsmall hcost ρ δ hρ hρ' hδ
  have hd := hsmall δ hδ
  have hbad := ht (t+a) t 0 le_rfl (by omega) (by omega) (by omega) (Nat.zero_le _)
    ρ δ hρ hρ' hd hδ ⊥ (by simp)
  exact (longEvent_le (Nat.le_add_right _ _) hρ (hρ'.trans hε') hd
    (pow_nonneg (by linarith : 0 ≤ β) t) hbad).trans hcost

end FiniteMath.Boundary.OneSide
end
