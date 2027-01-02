module
public import Review.NearFair.Profiles.LeadingPolynomial
public import Review.NearFair.Profiles.LeadingComparison
public import Review.NearFair.Profiles.AnalysisQuadratic
@[expose] public section
namespace NearFair.Profiles
open Filter Topology Finset Tikhomirov
open scoped Classical
noncomputable section

theorem card_badUnsignedCopyLabel_zero (n : ℕ) :
    Fintype.card (BadUnsignedCopyLabel n 0) = 0 := by
  let _ : IsEmpty (BadUnsignedCopyLabel n 0) := ⟨fun r => by
    have hbad : ¬ CopyPairsOnly (signedCopyPartition r.val.val (fun _ => false)) := by
      intro h
      exact r.property ((unsignedPairsOnly_iff_signed r.val.val (fun _ => false)).mpr h)
    have hlt := card_copyActiveRoots_lt_of_not_pairs
      (signedCopyPartition r.val.val (fun _ => false)) hbad
    rw [signedCopyPartition_defect, r.val.property] at hlt
    omega⟩
  exact Fintype.card_of_isEmpty

theorem tendsto_badUnsignedCount (k : ℕ) :
    Tendsto (fun n : ℕ => (Fintype.card (BadUnsignedCopyLabel n k) : ℝ)/(n:ℝ)^(2*k))
      atTop (𝓝 0) := by
  cases k with
  | zero => simp only [card_badUnsignedCopyLabel_zero, Nat.cast_zero, zero_div]; exact tendsto_const_nhds
  | succ k =>
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hc : (Fintype.card (BadUnsignedCopyLabel n (k+1)) : ℝ) ≤
          ((k+1)*2^(k+1)*(k+1)^(k+1) : ℝ)*(n:ℝ)^(2*(k+1)-1) := by
        exact_mod_cast card_badUnsignedCopyLabel_le n (k+1) hn
      exact div_le_div_of_nonneg_right hc (by positivity : (0:ℝ)≤(n:ℝ)^(2*(k+1)))
    · simpa only [mul_zero, mul_div_assoc] using
        (tendsto_pow_ratio_zero (a:=2*(k+1)-1) (b:=2*(k+1)) (by omega)).const_mul
          (((k+1)*2^(k+1)*(k+1)^(k+1) : ℝ))

/-- Lower-degree nonpair labels vanish after the crossover normalization. -/
theorem tendsto_leadingMoment_pair_error (k : ℕ) {δ : ℕ → ℝ} {t : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ =>
      (copyLevelSquareFirstMoment (1/2+δ n) n k -
        2*(Fintype.card (UnsignedCopyLevelLabel n k) : ℝ)*(pairPowerSum (1/2+δ n) n)^k) /
          ((n:ℝ)^(2*k)*((1/2:ℝ)^k)^n)) atTop (𝓝 0) := by
  have hA : Tendsto (fun n : ℕ => (1+4*(3:ℝ)^(2*k)*δ n^2)^n)
      atTop (𝓝 (Real.exp ((4*(3:ℝ)^(2*k))*t))) := by
    simpa only [zero_mul, add_zero] using
      tendsto_even_polynomial_pow (A:=4*(3:ℝ)^(2*k)) (B:=0) (D:=0) hδ
  have hQ : Tendsto (fun n : ℕ => pairPowerSum (1/2+δ n) n/(1/2:ℝ)^n)
      atTop (𝓝 (2*Real.cosh (4*t))) := tendsto_pair_orientation_profile hδ
  have hlim := ((tendsto_badUnsignedCount k).const_mul 2).mul
    ((hA.const_mul ((2:ℝ)^k)).add (hQ.pow k))
  have hz : Tendsto (fun n : ℕ =>
      2*((Fintype.card (BadUnsignedCopyLabel n k):ℝ)/(n:ℝ)^(2*k)) *
        ((2:ℝ)^k*(1+4*(3:ℝ)^(2*k)*δ n^2)^n+
          (pairPowerSum (1/2+δ n) n/(1/2:ℝ)^n)^k)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using hlim
  apply squeeze_zero_norm' (a:=fun n : ℕ =>
      2*((Fintype.card (BadUnsignedCopyLabel n k):ℝ)/(n:ℝ)^(2*k)) *
        ((2:ℝ)^k*(1+4*(3:ℝ)^(2*k)*δ n^2)^n+
          (pairPowerSum (1/2+δ n) n/(1/2:ℝ)^n)^k))
  · filter_upwards [eventually_abs_delta_le hδ (by norm_num : (0:ℝ)<1/2),
      eventually_ge_atTop 1] with n hd hn
    have hnpos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have hden : 0<(n:ℝ)^(2*k)*((1/2:ℝ)^k)^n := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
    apply (div_le_div_of_nonneg_right (leadingMoment_pair_comparison (n:=n) (k:=k) hd) hden.le).trans_eq
    have hb : ((1/2:ℝ)^k)^n = ((1/2:ℝ)^n)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [mul_pow ((1/2:ℝ)^k) (1+4*(3:ℝ)^(2*k)*δ n^2) n, hb,
      div_pow (pairPowerSum (1/2+δ n) n) ((1/2:ℝ)^n) k]
    field_simp
  · exact hz

/-- The hyperbolic-cosine profile for the actual copy first moment, for all fixed defects. -/
theorem tendsto_leadingMoment_bounded (k : ℕ) {δ : ℕ → ℝ} {t : ℝ}
    (hδ : Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => copyLevelSquareFirstMoment (1/2+δ n) n k /
      ((n:ℝ)^(2*k)*((1/2:ℝ)^k)^n)) atTop
        (𝓝 (2/(k.factorial:ℝ)*Real.cosh (4*t)^k)) := by
  have hQ : Tendsto (fun n : ℕ => pairPowerSum (1/2+δ n) n/(1/2:ℝ)^n)
      atTop (𝓝 (2*Real.cosh (4*t))) := tendsto_pair_orientation_profile hδ
  have happ := ((tendsto_unsignedCopyCount k).const_mul 2).mul (hQ.pow k)
  have hc : 2*(1/((2:ℝ)^k*(k.factorial:ℝ)))*(2*Real.cosh (4*t))^k =
      2/(k.factorial:ℝ)*Real.cosh (4*t)^k := by
    rw [mul_pow]
    field_simp
  rw [hc] at happ
  have hh := (tendsto_leadingMoment_pair_error k hδ).add happ
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hb : ((1/2:ℝ)^k)^n = ((1/2:ℝ)^n)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hb, div_pow (pairPowerSum (1/2+δ n) n) ((1/2:ℝ)^n) k]
  field_simp
  ring

#print axioms tendsto_leadingMoment_bounded
end
end NearFair.Profiles
