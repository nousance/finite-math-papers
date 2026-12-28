module

public import Review.ExpansionProof.OneLong
public import Review.ExpansionProof.OneTrim

@[expose] public section

/-!
# A uniform long-relation bound for all widths above the column cutoff

Keeping the row deficit fixed, add new rows until the column deficit
is exactly b. A long relation extends by zero, and every new row can
increase the rank by at most one. The width n stays unchanged.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter
open scoped Matrix

variable {a m k n t t' s : ℕ} {r p q : ℝ}

/-- Every completion by additional rows preserves the same rank deficit
and the support of the chosen left relation. -/
theorem longEvent_pad {f : Fin k → Fin m} (hf : Function.Injective f)
    {x : Sample m n} (hx : longEvent t s (subSample f id x)) :
    longEvent (t + (m-k)) s x := by
  obtain ⟨hr, u, hu, hs⟩ := hx
  have hnormal := (normal_iff_vecMul_eq_zero (subSample f id x) u).mpr hu
  refine ⟨(rank_pad_rows hf x).trans (Nat.add_le_add_right hr _),
    padRows f u, (normal_iff_vecMul_eq_zero x _).mp (hnormal.padRows_of_strip hf), ?_⟩
  rwa [twoSupport_padRows hf]

/-- With fixed width and row deficit, increasing the rank target while
adding the same number of rows can only increase the joint probability. -/
theorem longEvent_mono_rows (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : r+p+q = 1)
    (ht : t ≤ t') :
    prob r p q (longEvent (m := t+a) (l := n) t s) ≤
      prob r p q (longEvent (m := t'+a) (l := n) t' s) := by
  have hle := Nat.add_le_add_right ht a
  refine prob_extend hr hp hq hsum (Fin.castLE_injective hle) Function.injective_id ?_
  intro x hx
  have h := longEvent_pad (Fin.castLE_injective hle) hx
  rwa [show t + ((t'+a) - (t+a)) = t' by omega] at h

private theorem shift {d c : ℝ} (hd : 0 < d) (hdc : d < c) (b : ℕ) :
    ∀ᶠ k : ℕ in atTop, d^k ≤ c^(k+b) := by
  have hc := hd.trans hdc
  filter_upwards [Square.eventually_poly_mul_pow hd.le hdc ((c^b)⁻¹) 0] with k h
  rw [pow_zero, mul_one, inv_mul_lt_iff₀ (pow_pos hc _), mul_comm] at h
  rw [pow_add]
  exact h.le

/-- One cutoff, density window and exponential base suffice simultaneously
for every rank target with at least b extra columns. -/
theorem wide_long (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (T : ℝ) {θ : ℝ}
    (hθ : (1/2 : ℝ)^b < θ) :
    ∃ (s : ℕ) (c ε : ℝ), 2 ≤ s ∧ 0 < c ∧ c < θ ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, t+b ≤ n → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε →
      (n : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (longEvent (m := t+a) (l := n) t s) ≤ c^n := by
  obtain ⟨s, hs, h⟩ := long_tail a b ha hb (max 0 T) (le_max_left _ _)
  obtain ⟨c, hc, hcθ⟩ := exists_between hθ
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  have hd₀ : 0 < d := lt_trans (by positivity) hd
  obtain ⟨ε, hε, he⟩ := h d hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and (shift hd₀ hdc b))
  refine ⟨s, c, min ε 1, hs, hd₀.trans hdc, hcθ, lt_min hε zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop (N+b), Square.eventually_bias_small T]
    with n hn hsmall t ht ρ δ hρ hρ' hδ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show b ≤ n by omega)
  obtain ⟨hρw, hρ₁⟩ := le_min_iff.mp hρ'
  have hbias : (k : ℝ)*δ^2 ≤ max 0 T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k b)) (sq_nonneg δ)).trans
      (hδ.trans (le_max_right _ _))
  obtain ⟨hbound, hshift⟩ := hN k (by omega)
  have hsδ := hsmall δ hδ
  exact (longEvent_mono_rows hρ (pos_nonneg hρ₁ hsδ) (neg_nonneg hρ₁ hsδ)
    (pos_neg_sum _ _) (show t ≤ k by omega)).trans
      ((hbound ρ δ hρ hρw hbias).trans hshift)

end FiniteMath.Boundary.OneSide
end
