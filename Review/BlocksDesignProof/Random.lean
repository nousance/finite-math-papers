module

public import Review.BlocksDesignProof.Single

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Independent random blocks: the risk -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- The largest probability that two slots are both in the block. -/
def together (w : Blk ι b → ℝ) : ℝ := ⨆ p : {p : ι × ι // p.1 ≠ p.2}, hidden w p.1.1 p.1.2

theorem hidden_nonneg {w : Blk ι b → ℝ} (hw : weights w) (i k : ι) : 0 ≤ hidden w i k :=
  Finset.sum_nonneg fun B _ => (hw.1 B).le

theorem hidden_le {w : Blk ι b → ℝ} {i k : ι} (h : i ≠ k) : hidden w i k ≤ together w :=
  le_ciSup (f := fun p : {p : ι × ι // p.1 ≠ p.2} => hidden w p.1.1 p.1.2)
    (Set.finite_range _).bddAbove ⟨(i, k), h⟩

theorem together_nonneg {w : Blk ι b → ℝ} (hw : weights w) : 0 ≤ together w :=
  Real.iSup_nonneg fun p => hidden_nonneg hw _ _

/-- A positive lower bound for all block probabilities. -/
theorem exists_least {w : Blk ι b → ℝ} (hw : weights w) (hm : b < Fintype.card ι) :
    ∃ p, 0 < p ∧ p ≤ 1 ∧ (∀ B, p ≤ w B) ∧ ∀ i, p ≤ ∑ B with i ∉ B.1, w B := by
  have ne : (univ : Finset (Blk ι b)).Nonempty := by
    by_contra k
    rw [Finset.not_nonempty_iff_eq_empty] at k
    have := hw.2
    rw [k] at this; simp at this
  refine ⟨univ.inf' ne w, (Finset.lt_inf'_iff ne).mpr fun B _ => hw.1 B, ?_,
    fun B => Finset.inf'_le _ (mem_univ B), fun i => ?_⟩
  · obtain ⟨B, _⟩ := ne
    refine (Finset.inf'_le _ (mem_univ B)).trans ?_
    rw [← hw.2]
    exact Finset.single_le_sum (fun B _ => (hw.1 B).le) (mem_univ B)
  · obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq (s := univ.erase i) (n := b) (by
      rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]; omega)
    have out : i ∉ B := fun h => by simpa using hB h
    refine (Finset.inf'_le _ (mem_univ (⟨B, cB⟩ : Blk ι b))).trans ?_
    exact Finset.single_le_sum (f := w) (fun B _ => (hw.1 B).le)
      (Finset.mem_filter.mpr ⟨mem_univ _, out⟩)

section single
variable [Nonempty ι]

/-- Mean error over the results for given blocks. -/
def given {N : ℕ} (β : Fin N → Blk ι b) (n : ℕ) (q : ι → ℝ) : ℝ≥0∞ :=
  ∑ y : Fin N → Fin n → ι, ENNReal.ofReal (LostSample.draws (one (Measure.dirac q)) y) *
    wasserstein (single (pair β y)) (Measure.dirac q)

theorem draws_ofReal {μ : Measure (ι → ℝ)} (hμ : isLaw μ) (n N : ℕ) :
    ∑ y : Fin N → Fin n → ι, ENNReal.ofReal (LostSample.draws (one μ) y) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => LostSample.draws_nonneg (one_nonneg hμ) y,
    LostSample.draws_total (one_total hμ n), ENNReal.ofReal_one]

theorem given_le_one {N : ℕ} (β : Fin N → Blk ι b) (n : ℕ) {q : ι → ℝ} (hq : q ∈ simplex ι) :
    given β n q ≤ 1 := by
  rw [← draws_ofReal (dirac_law hq) n N]
  refine Finset.sum_le_sum fun y _ => ?_
  exact mul_le_of_le_one_right zero_le
    (wasserstein_le_one (dirac_law (nearest_mem _)) (dirac_law hq))

theorem given_le {N n : ℕ} (hn : 1 ≤ n) {β : Fin N → Blk ι b} {q : ι → ℝ} (hq : q ∈ simplex ι)
    (one' : ∀ i k, ¬ (seen β i).Nonempty → ¬ (seen β k).Nonempty → i = k) :
    given β n q ≤ ENNReal.ofReal (2 * ∑ i with (seen β i).Nonempty, 1 / √(n * (seen β i).card)) := by
  have p0 (y : Fin N → Fin n → ι) : 0 ≤ LostSample.draws (one (Measure.dirac q)) y :=
    LostSample.draws_nonneg (one_nonneg (dirac_law hq)) y
  calc given β n q ≤ ∑ y : Fin N → Fin n → ι, ENNReal.ofReal (LostSample.draws (one (Measure.dirac q)) y *
        (2 * ∑ i with (seen β i).Nonempty, |average β y i - q i|)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [ENNReal.ofReal_mul (p0 y)]
        refine mul_le_mul_right ((wasserstein_dirac _ _).trans (ENNReal.ofReal_le_ofReal ?_)) _
        exact (nearest_dist _ hq).trans (mul_le_mul_of_nonneg_left (guess_dist hq one' y) (by norm_num))
    _ = ENNReal.ofReal (2 * ∑ i with (seen β i).Nonempty, ∑ y : Fin N → Fin n → ι,
          LostSample.draws (one (Measure.dirac q)) y * |average β y i - q i|) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (p0 y)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact Finset.sum_le_sum fun i hi => average_error hn hq (Finset.mem_filter.mp hi).2

/-- The mean error for one type. -/
theorem single_error {w : Blk ι b → ℝ} (hw : weights w) {p : ℝ} (p0 : 0 < p)
    (hp : ∀ i, p ≤ ∑ B with i ∉ B.1, w B) {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) {q : ι → ℝ}
    (hq : q ∈ simplex ι) : drawnError w (single (ι := ι) (b := b) (n := n) (N := N)) (Measure.dirac q) ≤
      ENNReal.ofReal (2 * (Fintype.card ι * (√(2/p) + 2/p^2)) *
        ((n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ))) + (Fintype.card ι)^2 * together w ^ N) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have v0 (β : Fin N → Blk ι b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  let part (β : Fin N → Blk ι b) (i : ι) : ℝ :=
    if (seen β i).Nonempty then 1 / √(n * (seen β i).card) else 0
  let bad (β : Fin N → Blk ι b) (x : ι × ι) : ℝ :=
    if x.1 ≠ x.2 ∧ ∀ j, x.1 ∈ (β j).1 ∧ x.2 ∈ (β j).1 then 1 else 0
  have part0 (β i) : 0 ≤ part β i := by simp only [part]; split_ifs <;> positivity
  have bad0 (β x) : 0 ≤ bad β x := by simp only [bad]; split_ifs <;> norm_num
  have pt (β : Fin N → Blk ι b) : given β n q ≤ ENNReal.ofReal (2 * ∑ i, part β i + ∑ x, bad β x) := by
    have sp : 0 ≤ ∑ i, part β i := Finset.sum_nonneg fun i _ => part0 β i
    have sb : 0 ≤ ∑ x, bad β x := Finset.sum_nonneg fun x _ => bad0 β x
    by_cases one' : ∀ i k, ¬ (seen β i).Nonempty → ¬ (seen β k).Nonempty → i = k
    · refine (given_le hn hq one').trans (ENNReal.ofReal_le_ofReal ?_)
      have : ∑ i with (seen β i).Nonempty, 1 / √(n * (seen β i).card) = ∑ i, part β i := by
        rw [Finset.sum_filter]
      rw [this]; linarith
    · push Not at one'
      obtain ⟨i, k, hi, hk, ne⟩ := one'
      refine (given_le_one β n hq).trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have all {i : ι} (h : ¬ (seen β i).Nonempty) (j) : i ∈ (β j).1 := by
        by_contra c
        exact h ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, c⟩⟩
      have one : bad β (i, k) = 1 := if_pos ⟨ne, fun j => ⟨all (by simpa using hi) j, all (by simpa using hk) j⟩⟩
      have := Finset.single_le_sum (f := bad β) (fun x _ => bad0 β x) (mem_univ (i, k))
      linarith
  rw [drawnError_eq hw (dirac_law hq)]
  calc _ ≤ ∑ β : Fin N → Blk ι b, ENNReal.ofReal ((∏ j, w (β j)) * (2 * ∑ i, part β i + ∑ x, bad β x)) :=
        Finset.sum_le_sum fun β _ => by
          rw [ENNReal.ofReal_mul (v0 β)]
          exact mul_le_mul_right (pt β) _
    _ = ENNReal.ofReal (∑ β : Fin N → Blk ι b, (∏ j, w (β j)) * (2 * ∑ i, part β i + ∑ x, bad β x)) :=
        (ENNReal.ofReal_sum_of_nonneg fun β _ => mul_nonneg (v0 β) (add_nonneg
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => part0 β i))
          (Finset.sum_nonneg fun x _ => bad0 β x))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  have r1 (i : ι) : ∑ β : Fin N → Blk ι b, (∏ j, w (β j)) * part β i ≤
      (√(2/p) + 2/p^2) * ((n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ))) := by
    have t := few_tail hw (univ.filter fun B : Blk ι b => i ∉ B.1) p0 (hp i) hN
    set u := (n:ℝ)^(-(1/2:ℝ)) with hu
    set v := (N:ℝ)^(-(1/2:ℝ)) with hv
    have u0 : 0 < u := Real.rpow_pos_of_pos n0 _
    have ue : u = 1 / √n := by rw [hu, Real.rpow_neg n0.le, ← Real.sqrt_eq_rpow, one_div]
    have ve : v = 1 / √N := by rw [hv, Real.rpow_neg N0.le, ← Real.sqrt_eq_rpow, one_div]
    have cS (β : Fin N → Blk ι b) : (univ.filter fun j => β j ∈ univ.filter fun B : Blk ι b => i ∉ B.1) =
        seen β i := by ext j; simp [seen]
    simp only [cS] at t
    have pw (β : Fin N → Blk ι b) : part β i ≤ u * (√(2/p) * v) +
        u * (if ((seen β i).card : ℝ) < N * (p/2) then 1 else 0) := by
      simp only [part]
      split_ifs with h1 h2 h2
      · have c1 : (1:ℝ) ≤ (seen β i).card := by exact_mod_cast h1.card_pos
        have : 1 / √(n * (seen β i).card) ≤ u := by
          rw [ue]
          refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr n0) (Real.sqrt_le_sqrt ?_)
          nlinarith
        have : 0 ≤ u * (√(2/p) * v) := by positivity
        linarith
      · have k := not_lt.mp h2
        have e : u * (√(2/p) * v) = 1 / √(n * (N * (p/2))) := by
          rw [ue, ve, Real.sqrt_mul n0.le, Real.sqrt_mul N0.le, show 2/p = (p/2)⁻¹ by field_simp,
            Real.sqrt_inv]
          field_simp
        rw [mul_zero, add_zero, e]
        refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
        exact mul_le_mul_of_nonneg_left k n0.le
      · positivity
      · positivity
    calc _ ≤ ∑ β : Fin N → Blk ι b, ((∏ j, w (β j)) * (u * (√(2/p) * v)) +
          u * (if ((seen β i).card : ℝ) < N * (p/2) then ∏ j, w (β j) else 0)) := by
          refine Finset.sum_le_sum fun β _ => (mul_le_mul_of_nonneg_left (pw β) (v0 β)).trans (le_of_eq ?_)
          split_ifs <;> ring
      _ = u * (√(2/p) * v) + u * ∑ β : Fin N → Blk ι b with ((seen β i).card : ℝ) < N * (p/2),
            ∏ j, w (β j) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, weights_total hw, one_mul, ← Finset.mul_sum,
            Finset.sum_filter]
      _ ≤ u * (√(2/p) * v) + u * (2/p^2 * v) := by
          have : 2 / (p^2 * N) ≤ 2/p^2 * v := by
            have nv : (N:ℝ)⁻¹ ≤ v := by
              rw [hv, ← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
            calc 2 / (p^2 * N) = 2/p^2 * (N:ℝ)⁻¹ := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left nv (by positivity)
          have := mul_le_mul_of_nonneg_left (t.trans this) u0.le
          linarith
      _ = _ := by ring
  have r2 (x : ι × ι) : ∑ β : Fin N → Blk ι b, (∏ j, w (β j)) * bad β x ≤ together w ^ N := by
    by_cases ne : x.1 = x.2
    · have : ∀ β : Fin N → Blk ι b, bad β x = 0 := fun β => if_neg fun h => h.1 ne
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact pow_nonneg (together_nonneg hw) N
    · refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (hidden_nonneg hw x.1 x.2) (hidden_le ne) N)
      have pw : hidden w x.1 x.2 ^ N = ∑ β ∈ Fintype.piFinset fun _ : Fin N =>
          univ.filter fun B : Blk ι b => x.1 ∈ B.1 ∧ x.2 ∈ B.1, ∏ j, w (β j) := by
        rw [Finset.sum_prod_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
      rw [pw]
      simp only [bad, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext β
      simp [ne]
  have e : ∑ β : Fin N → Blk ι b, (∏ j, w (β j)) * (2 * ∑ i, part β i + ∑ x, bad β x) =
      2 * ∑ i, ∑ β : Fin N → Blk ι b, (∏ j, w (β j)) * part β i +
        ∑ x, ∑ β : Fin N → Blk ι b, (∏ j, w (β j)) * bad β x := by
    rw [Finset.sum_comm (s := (univ : Finset ι)), Finset.sum_comm (s := (univ : Finset (ι × ι))),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [e]
  have s1 := Finset.sum_le_card_nsmul univ _ _ fun i _ => r1 i
  have s2 := Finset.sum_le_card_nsmul univ _ _ fun x _ => r2 x
  rw [nsmul_eq_mul, Finset.card_univ] at s1 s2
  rw [Fintype.card_prod] at s2
  push_cast at s2
  calc _ ≤ 2 * (Fintype.card ι * ((√(2/p) + 2/p^2) * ((n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ))))) +
        Fintype.card ι * Fintype.card ι * together w ^ N := by linarith
    _ = _ := by ring

end single

end Design
end ChangingBlocks
