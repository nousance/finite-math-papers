module

public import Review.ExpansionProof.ConverseDelta
public import Review.ExpansionProof.CorrectionProbability

@[expose] public section

/-!
# Strict errors above the natural cutoff

When h < a+b-1, twice the natural base still fits under 2^(-h). The
relaxed two-strip bound therefore suffices for the tail. The point
probability uses the same argument with both deficits increased by one.
This also gives the varying-law assertion at the end of §17.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion Expansion.Correction

variable {a b h d j : ℕ} {D : Bool} {T : ℝ} {ρ δ : ℕ → ℝ}

theorem interior_tail (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b)
    (hh : h < a+b-1) :
    Below ((1/2:ℝ)^h) (fun t => |tailDelta D h a b t (ρ t) (δ t)|) := by
  have hR := borders_relaxed H (by norm_num : (1:ℝ) < 2)
  have hU := localized H (by norm_num) hR a b ha hb
  have hpow : 2 * (1/2:ℝ)^(a+b-1) ≤ (1/2)^h := by
    calc
      _ ≤ 2 * (1/2:ℝ)^(h+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh) (by norm_num)
      _ = _ := by rw [pow_succ]; ring
  refine ((tail_distance H ha hb hh.le).add (outside_of_localized H hU hpow)).mono ?_
  filter_upwards [outside_nonneg H h a b] with t ht
  simpa only [sub_zero, abs_of_nonneg ht] using
    abs_sub_le (tailDelta D h a b t (ρ t) (δ t)) (outside D h a b t (ρ t) (δ t)) 0

theorem interior_deltas (H : Admissible D T ρ δ) (ha : 0 < a) (hb : 0 < b)
    (hh : h < a+b-1) :
    Below ((1/2:ℝ)^h) (fun t =>
      |tailDelta D h a b t (ρ t) (δ t)| + |pointDelta D h a b t (ρ t) (δ t)|) := by
  refine (interior_tail H ha hb hh).add ?_
  apply Below.shift (j := 1)
  have hp := interior_tail (h := h) (H.shift 1) (Nat.succ_pos a) (Nat.succ_pos b) (by omega)
  have ht : Below ((1/2:ℝ)^h) (fun t =>
      |tailDelta D h a b (t+1) (ρ (t+1)) (δ (t+1))|) := by
    obtain ⟨c, hc, hc', he⟩ := interior_tail H ha hb hh
    refine ⟨c, hc, hc', ?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with t ht
    exact ht.trans (pow_le_pow_of_le_one hc.le (hc'.le.trans
      (pow_le_one₀ (by norm_num) (by norm_num))) (by omega))
  refine (ht.add hp).mono (Eventually.of_forall fun t => ?_)
  rw [pointDelta_succ]
  exact abs_sub _ _

/-- The varying-law correction in the case d+j>2 needs only the coarse
square bound. The law at column count n stays fixed in both tails. -/
theorem correction_interior (H : Admissible true T ρ δ) (hd : 0 < d) (hj : 2 < d+j) :
    ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧
      ∀ᶠ n : ℕ in atTop, estimate d j n (ρ n) (δ n) θ := by
  obtain ⟨c, hc, hc', he⟩ := interior_deltas (h := d+1) (H.shift (d+j)) hd
    (show 0 < d+j by omega) (by omega)
  obtain ⟨θ, hcθ, hθ⟩ := exists_between hc'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and (eventually_shift_pow hc hcθ (d+j)))
  refine ⟨θ, hc.trans hcθ, hθ, ?_⟩
  filter_upwards [eventually_ge_atTop (N+(d+j))] with n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show d+j ≤ n by omega)
  have ht := hN t (by omega)
  have hsum := ht.1.trans ht.2
  exact estimate_of_formula
    ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hsum,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hsum⟩

end FiniteMath.Boundary.Converse
end
