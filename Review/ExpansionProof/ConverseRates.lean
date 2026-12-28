module

public import Review.ExpansionProof.ConverseDefs
public import Review.ExpansionProof.ExpansionRates

@[expose] public section

/-!
# Exponential rates for single sequences

The comparison base uses n = t + b. To pass from its real limsup to an
eventual majorant we first verify boundedness of the sequence of roots.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion
open scoped Topology

variable {B C c d T : ℝ} {D : Bool} {f g ρ δ : ℕ → ℝ}

def Below (B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < B ∧ ∀ᶠ t : ℕ in atTop, f t ≤ c^t

def expBase (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  limsup (fun t : ℕ => (f t) ^ (((t+b:ℕ):ℝ)⁻¹)) atTop

theorem eventually_shift_pow (hc : 0 < c) (hcd : c < d) (j : ℕ) :
    ∀ᶠ t : ℕ in atTop, c^t ≤ d^(t+j) := by
  have hd := hc.trans hcd
  filter_upwards [Square.eventually_poly_mul_pow hc.le hcd ((d^j)⁻¹) 0] with t ht
  rw [pow_zero, mul_one, inv_mul_lt_iff₀ (pow_pos hd _), mul_comm] at ht
  rw [pow_add]
  exact ht.le

namespace Below

theorem mono (hf : Below B f) (h : ∀ᶠ t in atTop, g t ≤ f t) : Below B g := by
  obtain ⟨c, hc, hcB, he⟩ := hf
  exact ⟨c, hc, hcB, (h.and he).mono fun _ ht => ht.1.trans ht.2⟩

theorem add (hf : Below B f) (hg : Below B g) : Below B (fun t => f t + g t) := by
  obtain ⟨c, hc, hcB, he⟩ := hf
  obtain ⟨d, hd, hdB, he'⟩ := hg
  obtain ⟨e, hme, heB⟩ := exists_between (max_lt hcB hdB)
  have hm := hc.trans_le (le_max_left c d)
  refine ⟨e, hm.trans hme, heB, ?_⟩
  filter_upwards [he, he', Square.eventually_poly_mul_pow hm.le hme 2 0] with t ht ht' hsum
  rw [pow_zero, mul_one, two_mul] at hsum
  exact (add_le_add (ht.trans (pow_le_pow_left₀ hc.le (le_max_left _ _) _))
    (ht'.trans (pow_le_pow_left₀ hd.le (le_max_right _ _) _))).trans hsum.le

theorem shift {j : ℕ} (hf : Below B (fun t => f (t+j))) : Below B f := by
  obtain ⟨c, hc, hcB, he⟩ := hf
  obtain ⟨d, hcd, hdB⟩ := exists_between hcB
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and (eventually_shift_pow hc hcd j))
  refine ⟨d, hc.trans hcd, hdB, ?_⟩
  filter_upwards [eventually_ge_atTop (N+j)] with t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ t by omega)
  exact (hN k (by omega)).1.trans (hN k (by omega)).2

theorem of_uniform (H : Admissible D T ρ δ) {F : ℕ → ℝ → ℝ → ℝ}
    (h : StrictRate D B T F) : Below B (fun t => F t (ρ t) (δ t)) := by
  obtain ⟨c, η, hc, hcB, hη, hbound⟩ := h
  refine ⟨c, hc, hcB, ?_⟩
  filter_upwards [H.window hη, hbound] with t ht hb
  exact hb _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

theorem expBase_lt (hf : Below B f) (hn : ∀ᶠ t in atTop, 0 ≤ f t) (b : ℕ) :
    expBase b f < B := by
  obtain ⟨c, hc, hcB, he⟩ := hf
  obtain ⟨d, hcd, hdB⟩ := exists_between hcB
  refine lt_of_le_of_lt (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ (hn.mono fun t h => Real.rpow_nonneg h _)) ?_) hdB
  filter_upwards [hn, he, eventually_shift_pow hc hcd b, eventually_gt_atTop 0]
    with t ht he' hs ht'
  exact (Real.rpow_le_rpow ht (he'.trans hs) (by positivity : 0 ≤ ((t+b:ℕ):ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (hc.trans hcd).le (by omega))

end Below

/-- The boundedness hypothesis is needed because a real limsup is defined
even for a sequence unbounded above. -/
theorem expBase_lt_iff (b : ℕ) (hB : 0 < B) (hB' : B ≤ 1)
    (hn : ∀ᶠ t in atTop, 0 ≤ f t) (hb : ∀ᶠ t in atTop, f t ≤ C) :
    expBase b f < B ↔ Below B f := by
  refine ⟨?_, fun h => h.expBase_lt hn b⟩
  intro h
  obtain ⟨c, hmc, hcB⟩ := exists_between (max_lt hB h)
  obtain ⟨hc, he⟩ := max_lt_iff.mp hmc
  have hC : 1 ≤ max 1 C := le_max_left _ _
  have hu : IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℕ => f t ^ (((t+b:ℕ):ℝ)⁻¹)) := by
    refine isBoundedUnder_of_eventually_le (a := max 1 C) ?_
    filter_upwards [hn, hb, eventually_gt_atTop 0] with t ht hbound ht'
    have hpow : f t ≤ (max 1 C)^(t+b) :=
      (hbound.trans (le_max_right _ _)).trans (le_self_pow₀ hC (by omega))
    exact (Real.rpow_le_rpow ht hpow (by positivity : 0 ≤ ((t+b:ℕ):ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast (zero_le_one.trans hC) (by omega))
  refine ⟨c, hc, hcB, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt he hu, hn, eventually_gt_atTop 0]
    with t ht hn' ht'
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hn' _) ht.le (t+b)
  rw [Real.rpow_inv_natCast_pow hn' (by omega)] at hpow
  exact hpow.trans (pow_le_pow_of_le_one hc.le (hcB.le.trans hB') (Nat.le_add_right t b))

end FiniteMath.Boundary.Converse
end
