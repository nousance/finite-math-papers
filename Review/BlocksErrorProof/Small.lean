module

public import Review.BlocksErrorProof.Degree

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The two cases of the degree bound -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}

theorem integral_zero {f : (ι → ℝ) → ℝ} {k : ℕ} {U : Fin k → ι → ℝ}
    (hU : ∀ᵐ p ∂μ, ∃ j, p = U j) (hf : ∀ j, f (U j) = 0) : ∫ p, f p ∂μ = 0 := by
  refine integral_eq_zero_of_ae (hU.mono fun p hp => ?_)
  obtain ⟨j, rfl⟩ := hp
  exact hf j

theorem centred_zero {k : ℕ} (U : Fin k → ι → ℝ) (x : Fin k → ι) (w : ι → ℕ) (j : Fin k) :
    centred x (fun j => U j (x j)) w (U j) = 0 := by
  unfold centred
  rw [Finset.prod_eq_zero (mem_univ j) (sub_self _), zero_mul]

theorem numbers {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 8 * (r:ℝ) + 1 ≤ R) : 9 ≤ R := by
  have : (1:ℝ) ≤ r := by exact_mod_cast hr
  linarith

theorem powers {R : ℝ} (hR : 9 ≤ R) {k u : ℕ} (hk : 1 ≤ k) (hu : k ≤ u) :
    (2:ℝ) ^ k * 9 ≤ 2 * R ^ u := by
  have h1 : (9:ℝ) ^ k ≤ R ^ u := (pow_le_pow_left₀ (by norm_num) hR k).trans
    (pow_le_pow_right₀ (by linarith) hu)
  have h2 : ∀ k, 1 ≤ k → (2:ℝ) ^ k * 9 ≤ 2 * 9 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [pow_succ, pow_succ]
      nlinarith [pow_pos (show (0:ℝ) < 9 by norm_num) k]
  linarith [h2 k hk]

/-- Both laws are carried by the k points U, and r = k-1. -/
theorem degree_finite (hμ : isLaw μ) (hν : isLaw ν) {r : ℕ} (hr : 1 ≤ r) {R : ℝ}
    (hR : 8 * (r:ℝ) + 1 ≤ R) {U : Fin (r+1) → ι → ℝ} (hU : ∀ j i, |U j i| ≤ 1)
    (hUμ : ∀ᵐ p ∂μ, ∃ j, p = U j) (hUν : ∀ᵐ p ∂ν, ∃ j, p = U j)
    {g : ι → ℕ} (hg : moment μ ν g ≠ 0) (deg : ∑ i, g i ≤ 2 * r)
    (top : ∀ a : ι → ℕ, ∑ i, a i ≤ 2 * r →
      weight r R a * |moment μ ν a| ≤ weight r R g * |moment μ ν g|) : ∑ i, g i ≤ r := by
  by_contra big
  have R9 := numbers hr hR
  obtain ⟨v, hv, sv⟩ := exists_part (show r+1 ≤ ∑ i, g i by omega)
  obtain ⟨x, hx⟩ := exists_count _ v sv
  let w : ι → ℕ := fun i => g i - v i
  have hw : tally univ x + w = g := by
    rw [tally_univ, hx]
    funext i
    have := hv i
    simp only [Pi.add_apply, w]; omega
  have vanish : gap μ ν (centred x (fun j => U j (x j)) w) = 0 := by
    unfold gap
    rw [integral_zero hUμ (centred_zero U x w), integral_zero hUν (centred_zero U x w), sub_zero]
  have small : ∀ s : Finset (Fin (r+1)), s ≠ univ →
      |moment μ ν (tally s x + w)| ≤ |moment μ ν g| / R ^ (3*r) := by
    intro s hs
    rw [le_div_iff₀ (by positivity), mul_comm]
    have le : ∀ i, (tally s x + w) i ≤ g i := fun i => by
      rw [← hw]; exact Nat.add_le_add_right (tally_mono (Finset.subset_univ s) x i) _
    have ds : ∑ i, (tally s x + w) i + (r + 1 - s.card) = ∑ i, g i := by
      have h1 : ∑ i, (tally univ x + w) i = ∑ i, g i := by rw [hw]
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_tally, card_univ, Fintype.card_fin] at h1 ⊢
      have := (Finset.card_le_univ s); rw [Fintype.card_fin] at this
      omega
    have hs' : s.card < r + 1 := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
      simpa using this
    refine lower (r := r) (s := 4*r) (by linarith) (abs_nonneg _) (abs_nonneg _) (top _ (by omega))
      ds (by omega) (squares_le le (fun i => ?_) ds) (by omega)
    have h1 := le_total_degree g i
    have h2 := le i
    omega
  have h1 := leading_le hμ hν x (fun j => hU j (x j)) w (by positivity) small
  rw [hw, vanish, abs_zero, zero_add, Fintype.card_fin, ← mul_div_assoc,
    le_div_iff₀ (by positivity)] at h1
  have h2 := powers R9 (show 1 ≤ r+1 by omega) (show r+1 ≤ 3*r by omega)
  have h3 := abs_pos.mpr hg
  have h4 : R ^ (3*r) ≤ 2 ^ (r+1) := le_of_mul_le_mul_left (h1.trans_eq (mul_comm _ _)) h3
  have h5 : (0:ℝ) < 2 ^ (r+1) := by positivity
  linarith

/-- The first law is carried by the h points U, and r = 2h. -/
theorem degree_law (hμ : isLaw μ) (hν : isLaw ν) {r h : ℕ} (hh : 1 ≤ h) (hr : r = 2 * h) {R : ℝ}
    (hR : 8 * (r:ℝ) + 1 ≤ R) {U : Fin h → ι → ℝ} (hU : ∀ j i, |U j i| ≤ 1)
    (hUμ : ∀ᵐ p ∂μ, ∃ j, p = U j)
    {g : ι → ℕ} (hg : moment μ ν g ≠ 0) (deg : ∑ i, g i ≤ 2 * r)
    (top : ∀ a : ι → ℕ, ∑ i, a i ≤ 2 * r →
      weight r R a * |moment μ ν a| ≤ weight r R g * |moment μ ν g|) : ∑ i, g i ≤ r := by
  by_contra big
  have hr1 : 1 ≤ r := by omega
  have R9 := numbers hr1 hR
  obtain ⟨v, hv, sv⟩ := exists_part (show r ≤ ∑ i, g i by omega)
  obtain ⟨u, u', split, su, su', near, near'⟩ := exists_halves (sv.trans hr)
  obtain ⟨x, hx⟩ := exists_count _ u su
  obtain ⟨x', hx'⟩ := exists_count _ u' su'
  let w : ι → ℕ := fun i => g i - v i
  let c : Fin h → ℝ := fun j => U j (x j)
  let c' : Fin h → ℝ := fun j => U j (x' j)
  let f := centred x c 0
  let f' := centred x' c' 0
  have cont : Continuous f := centred_continuous _ _ _
  have cont' : Continuous f' := centred_continuous _ _ _
  -- the products with two factors
  have two : ∀ (y z : Fin h → ι) (d e : Fin h → ℝ) (w : ι → ℕ) p,
      centred (Sum.elim y z) (Sum.elim d e) w p =
        centred y d 0 p * centred z e 0 p * mon w p := by
    intro y z d e w p
    simp only [centred, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, mon_zero, mul_one]
  have tallies : ∀ y z : Fin h → ι, tally univ (Sum.elim y z) = count y + count z := by
    intro y z
    funext i
    simp only [tally, count, Pi.add_apply, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    congr 1
  have hw : tally univ (Sum.elim x x') + w = g := by
    rw [tallies, hx, hx']
    funext i
    have := hv i
    have := split i
    simp only [Pi.add_apply, w]; omega
  have cb : ∀ j, |Sum.elim c c' j| ≤ 1 := by rintro (j | j) <;> exact hU _ _
  -- squares
  have square : ∀ (y : Fin h → ι) (o : ι → ℕ), count y = o → (∀ i, o i ≤ h) →
      (∀ i, v i ≤ 2 * o i + 1) → ∫ p, centred y (fun j => U j (y j)) 0 p ^ 2 ∂ν ≤
        2 ^ r * (|moment μ ν g| / R ^ r) := by
    intro y o ho oh near
    have e : ∫ p, centred y (fun j => U j (y j)) 0 p ^ 2 ∂ν =
        -gap μ ν (centred (Sum.elim y y) (Sum.elim (fun j => U j (y j)) fun j => U j (y j)) 0) := by
      unfold gap
      rw [integral_zero (μ := μ) hUμ fun j => by rw [two, centred_zero]; ring]
      rw [zero_sub, neg_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only
      rw [two, mon_zero]; ring
    rw [e]
    have hc : Fintype.card (Fin h ⊕ Fin h) = r := by simp; omega
    rw [← hc]
    refine (neg_le_abs _).trans (centred_le hμ hν _ (by rintro (j | j) <;> exact hU _ _) 0 fun s => ?_)
    rw [hc, le_div_iff₀ (by positivity), mul_comm, add_zero]
    have le : ∀ i, tally s (Sum.elim y y) i ≤ 2 * o i := fun i =>
      (tally_mono (Finset.subset_univ s) _ i).trans (by
        rw [tallies, ho, Pi.add_apply]; omega)
    have cs : s.card ≤ r := by rw [← hc]; exact Finset.card_le_univ s
    have ds := sum_tally s (Sum.elim y y)
    have so : ∑ i, 2 * o i = r := by rw [← Finset.mul_sum, ← ho, sum_count, hr]
    refine lower (r := r) (e := ∑ i, g i - s.card) (s := 6*r) (by linarith) (abs_nonneg _)
      (abs_nonneg _) (top _ (by omega)) (by omega) (by omega) ?_ (by omega)
    have s1 := squares_le (c := 4*r) hv (fun i => by
      have h1 := le_total_degree g i
      have h2 := hv i
      omega) (show ∑ i, v i + (∑ i, g i - r) = ∑ i, g i by omega)
    have s2 : squares v ≤ squares (fun i => 2 * o i) + 2 * r := by
      have : ∑ i, v i ^ 2 ≤ ∑ i, ((2 * o i) ^ 2 + 2 * v i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := near i
        rcases Nat.lt_or_ge (2 * o i) (v i) with h | h
        · rw [show v i = 2 * o i + 1 by omega]; nlinarith
        · nlinarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sv] at this
      exact this
    have s3 := squares_le (a := tally s (Sum.elim y y)) (g := fun i => 2 * o i) (c := 2*r) le
      (fun i => by have h1 := le i; have h2 := oh i; omega)
      (show ∑ i, tally s (Sum.elim y y) i + (r - s.card) = ∑ i, 2 * o i by omega)
    have s4 : 2 * r ≤ 2 * r * (∑ i, g i - r) := Nat.le_mul_of_pos_right _ (by omega)
    have s5 : ∑ i, g i - s.card = (∑ i, g i - r) + (r - s.card) := by omega
    rw [s5]
    nlinarith
  have uh : ∀ i, u i ≤ h := fun i => su ▸ le_total_degree u i
  have uh' : ∀ i, u' i ≤ h := fun i => su' ▸ le_total_degree u' i
  have q1 := square x u hx uh near
  have q2 := square x' u' hx' uh' near'
  -- the mixed product
  have mixed : |gap μ ν (centred (Sum.elim x x') (Sum.elim c c') w)| ≤
      2 ^ r * (|moment μ ν g| / R ^ r) := by
    have e : gap μ ν (centred (Sum.elim x x') (Sum.elim c c') w) =
        -∫ p, f p * f' p * mon w p ∂ν := by
      unfold gap
      rw [integral_zero (μ := μ) hUμ fun j => by rw [two, centred_zero]; ring, zero_sub]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => two _ _ _ _ _ _)
    rw [e, abs_neg]
    have i1 : Integrable (fun p => f p ^ 2) ν := hν.integrable (cont.pow 2)
    have i2 : Integrable (fun p => f' p ^ 2) ν := hν.integrable (cont'.pow 2)
    calc _ ≤ ∫ p, |f p * f' p * mon w p| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ p, (f p ^ 2 + f' p ^ 2) / 2 ∂ν := by
          refine integral_mono_ae (hν.integrable (by have := mon_continuous w; fun_prop))
            ((i1.add i2).div_const 2) (hν.2.mono fun p hp => ?_)
          simp only
          rw [abs_mul, abs_of_nonneg (mon_nonneg hp w)]
          refine (mul_le_of_le_one_right (abs_nonneg _) (mon_le_one hp w)).trans ?_
          rw [abs_mul, ← sq_abs (f p), ← sq_abs (f' p)]
          nlinarith [sq_nonneg (|f p| - |f' p|)]
      _ = (∫ p, f p ^ 2 ∂ν + ∫ p, f' p ^ 2 ∂ν) / 2 := by
          rw [integral_div, integral_add i1 i2]
      _ ≤ _ := by linarith
  have small : ∀ s : Finset (Fin h ⊕ Fin h), s ≠ univ →
      |moment μ ν (tally s (Sum.elim x x') + w)| ≤ |moment μ ν g| / R ^ (3*r) := by
    intro s hs
    rw [le_div_iff₀ (by positivity), mul_comm]
    have le : ∀ i, (tally s (Sum.elim x x') + w) i ≤ g i := fun i => by
      rw [← hw]; exact Nat.add_le_add_right (tally_mono (Finset.subset_univ s) _ i) _
    have hs' : s.card < r := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
      rw [card_univ] at this
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    have ds : ∑ i, (tally s (Sum.elim x x') + w) i + (r - s.card) = ∑ i, g i := by
      have h1 : ∑ i, (tally univ (Sum.elim x x') + w) i = ∑ i, g i := by rw [hw]
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_tally, card_univ, Fintype.card_fin,
        Fintype.card_sum] at h1 ⊢
      omega
    refine lower (r := r) (s := 4*r) (by linarith) (abs_nonneg _) (abs_nonneg _) (top _ (by omega))
      ds (by omega) (squares_le le (fun i => ?_) ds) (by omega)
    have h1 := le_total_degree g i
    have h2 := le i
    omega
  have h1 := leading_le hμ hν (Sum.elim x x') cb w (by positivity) small
  have hc : Fintype.card (Fin h ⊕ Fin h) = r := by simp; omega
  rw [hw, hc] at h1
  have p1 := powers R9 hr1 le_rfl
  have p2 := powers R9 hr1 (show r ≤ 3*r by omega)
  have h3 := abs_pos.mpr hg
  have b1 : 2 ^ r * (|moment μ ν g| / R ^ r) ≤ 2/9 * |moment μ ν g| := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have b2 : 2 ^ r * (|moment μ ν g| / R ^ (3*r)) ≤ 2/9 * |moment μ ν g| := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  linarith

end ChangingBlocks
