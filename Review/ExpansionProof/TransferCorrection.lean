module

public import Review.ExpansionProof.ConverseHSW
public import Review.ExpansionProof.ConversePolyRates
public import Review.ExpansionProof.ConversePolySquare
public import Review.ExpansionProof.CorrectionAsymptotic
public import Review.ExpansionProof.LiftSix
public import Review.ExpansionProof.PolyStrips
public import Review.ExpansionProof.TransferCorrectionInterior

@[expose] public section

/-!
# Fair-sign corrections from the two external inputs

The column count is n, the row count is m = n-j and the target rank
is m-d. The natural base is 2^(-(2d+j-1)). Equality with the correction
cutoff 2^(-(d+1)) occurs exactly at d+j=2. Only this case needs the
covering and random-span hypotheses.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Topology Asymptotics Expansion Expansion.Correction

variable {d j : ℕ}

/-- A strict exponential estimate for every interior pair, independent
of both external inputs. -/
theorem interior_fair (hd : 0 < d) (hj : 2 < d+j) : FairPolynomial d j := by
  obtain ⟨θ, hθ, hθ', he⟩ := correction_interior (Admissible.fair true) hd hj
  refine ⟨θ, hθ, hθ', ?_⟩
  filter_upwards [he, eventually_ge_atTop j] with n hn hjn
  have h := correction_polynomial (Nat.sub_add_cancel hjn) (Lift.card_spanned_eq_sixRows (n-j) d)
  rw [estimate, h 1, h 0] at hn
  exact hn

private theorem rapid_at_correction (hH : HSWCover) (hX : XieSpan)
    (hd : 0 < d) (hj : 2 ≤ d+j) :
    Rapid (cutoff d) (fun t =>
      |tailDelta true (d+1) d (d+j) t 0 0| + |pointDelta true (d+1) d (d+j) t 0 0|) := by
  have hb : 0 < d+j := by omega
  rcases eq_or_lt_of_le hj with h | h
  · have hA := polyAtoms_of_HSW hH
    have hu := rapid_unlocalized hA (rapid_square hA hX)
    have he := rapid_deltas hu true hd hb
    rw [show d+(d+j)-1 = d+1 by omega] at he
    exact he
  · exact (interior_deltas (h := d+1) (Admissible.fair true) hd hb (by omega)).rapid

/-- Both probabilities with their strict terms removed. The copy
correction uses e = 1 for the tail and e = 0 for the point. -/
theorem corrected_bound (hH : HSWCover) (hX : XieSpan)
    (hd : 0 < d) (hj : 2 ≤ d+j) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |tailR d j n 0 0 - cutoff d ^ n * polynomial d j (n-j) 1| ≤
          (n:ℝ)^(-A) * cutoff d ^ n ∧
      |pointR d j n 0 0 - cutoff d ^ n * polynomial d j (n-j) 0| ≤
          (n:ℝ)^(-A) * cutoff d ^ n := by
  have h := (rapid_at_correction hH hX hd hj).real_order
    (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (by unfold cutoff; positivity) (d+j) A
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+(d+j))] with n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show d+j ≤ n by omega)
  have he := hN t (by omega)
  have hb := And.intro ((le_add_of_nonneg_right (abs_nonneg _)).trans he)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans he)
  have hmn : t+d+j = t+(d+j) := by omega
  have hc := correction_polynomial hmn (Lift.card_spanned_eq_sixRows (t+d) d)
  unfold tailDelta pointDelta at hb
  rw [show (1/2:ℝ)^(d+1) = cutoff d from rfl, sides_point hmn, sides_tail hmn,
    hc 1, hc 0] at hb
  unfold tailR pointR
  rw [show t+(d+j)-j = t+d by omega]
  simpa only [Nat.add_le_add_iff_right, Nat.add_right_cancel_iff, sub_sub] using hb

private theorem of_abs {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ g n) :
    f =O[atTop] g := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h] with n hn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hn.trans (le_abs_self _)

/-- The conditional assertion of §17, with arbitrary real power A. -/
theorem corrected_polynomial (hH : HSWCover) (hX : XieSpan)
    (hd : 0 < d) (hj : 2 ≤ d+j) (A : ℝ) :
    let rate := fun n : ℕ => (n:ℝ)^(-A) * cutoff d ^ n
    ((fun n => tailR d j n 0 0 - cutoff d ^ n * polynomial d j (n-j) 1) =O[atTop] rate) ∧
    ((fun n => pointR d j n 0 0 - cutoff d ^ n * polynomial d j (n-j) 0) =O[atTop] rate) := by
  have h := corrected_bound hH hX hd hj A
  exact ⟨of_abs (h.mono fun _ hn => hn.1), of_abs (h.mono fun _ hn => hn.2)⟩

private theorem normalized_of_bound (hd : 0 < d) {e : ℝ} {f : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      |f n - cutoff d ^ n * polynomial d j (n-j) e| ≤ (n:ℝ)^(-(1:ℝ)) * cutoff d ^ n) :
    Tendsto (fun n : ℕ => f n / ((n:ℝ)^exponent d * cutoff d ^ n))
      atTop (𝓝 (constant d j)) := by
  have hb : 0 < cutoff d := by unfold cutoff; positivity
  have hz : Tendsto (fun n : ℕ =>
      (f n - cutoff d ^ n * polynomial d j (n-j) e) / cutoff d ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    filter_upwards [h] with n hn
    rw [Function.comp_apply, abs_div, abs_of_pos (pow_pos hb _), div_le_iff₀ (pow_pos hb _)]
    rwa [Real.rpow_neg_one] at hn
  have hk : exponent d ≠ 0 := by have := exponent_gt d; omega
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^exponent d) atTop atTop :=
    (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop
  have ht := (hz.div_atTop hp).add (polynomial_limit hd j e)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  ring

/-- The limiting coefficient is unchanged by the inverse-power error. -/
theorem corrected_limit (hH : HSWCover) (hX : XieSpan)
    (hd : 0 < d) (hj : 2 ≤ d+j) :
    Tendsto (fun n : ℕ => tailR d j n 0 0 / ((n:ℝ)^exponent d * cutoff d ^ n))
      atTop (𝓝 (constant d j)) ∧
    Tendsto (fun n : ℕ => pointR d j n 0 0 / ((n:ℝ)^exponent d * cutoff d ^ n))
      atTop (𝓝 (constant d j)) := by
  have h := corrected_bound hH hX hd hj 1
  exact ⟨normalized_of_bound (e := 1) hd (h.mono fun _ hn => hn.1),
    normalized_of_bound (e := 0) hd (h.mono fun _ hn => hn.2)⟩

end FiniteMath.Boundary.Converse
end
