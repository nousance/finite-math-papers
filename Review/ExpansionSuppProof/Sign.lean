module

public import Review.ExpansionSuppProof.Moments
public import Review.ExpansionSuppProof.Roots

@[expose] public section

/-! # The sign of the remainder -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Correction Window
open scoped Classical

variable {m n d j : ℕ} {ρ δ : ℝ}

theorem law_nonneg (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (x : Draw m n) : 0 ≤ law ρ δ x := by
  rw [← law_flip]
  exact weight_nonneg h0 (pos_nonneg h1 hδ) (neg_nonneg h1 hδ) _

theorem law_sum (ρ δ : ℝ) (m n : ℕ) : ∑ x : Draw m n, law ρ δ x = 1 := by
  rw [← weight_sum (pos_neg_sum ρ δ) m n]
  exact Fintype.sum_equiv (flipEquiv m n) _ _ fun x => (law_flip ρ δ x).symm

theorem number_zero (L : Finset (Witness m n)) (x : Draw m n) :
    number (L : Set (Witness m n)) x = 0 ↔ x ∉ union (L : Set (Witness m n)) := by
  rw [number_eq, sum_eq_zero_iff]
  unfold union
  simp

theorem rank_of_union {x : Draw m n} (h : x ∈ union (full d m n)) : (real x).rank + d ≤ m := by
  obtain ⟨w, hw, hx⟩ := h
  rw [← real_flip]
  cases w with
  | inl H =>
    have hd := (mem_strict.mp (mem_listed.mp hw)).2.1
    exact (Nat.add_le_add_right (rank_le_of_occurs (holds_inl.mp hx)) d).trans hd.le
  | inr H =>
    obtain ⟨he, hw⟩ : m = n ∧ H ∈ listed n d := hw
    have hd := (mem_strict.mp (mem_listed.mp hw)).2.1
    have hr := rank_le_of_occurs (holds_inr.mp hx)
    rw [realMat_transpose, Matrix.rank_transpose] at hr
    omega

/-- The excess of missed matrices over the remainder is at most the overlap. -/
theorem excess (hn : 1 ≤ n) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (point : Bool) :
    0 ≤ missed point d j n ρ δ - remainder point d j n ρ δ ∧
      missed point d j n ρ δ - remainder point d j n ρ δ ≤ overlap d j n ρ δ := by
  have key : ∀ x : Draw (n-j) n,
      let N := number (full d (n-j) n) x
      let a : ℝ := (if x ∈ target point d (n-j) n ∩ (union (full d (n-j) n))ᶜ then 1 else 0) -
        ((if x ∈ target point d (n-j) n then 1 else 0) - N)
      0 ≤ a ∧ a ≤ (if x ∈ target false (d+1) (n-j) n then 1 else 0) + (N.choose 2 : ℝ) := by
    intro x
    dsimp only
    have hz := number_zero (list d (n-j) n) x
    rw [coe_list] at hz
    by_cases hu : x ∈ union (full d (n-j) n)
    · have hr := rank_of_union hu
      have hN : 1 ≤ number (full d (n-j) n) x := by
        by_contra h
        exact hz.mp (by omega) hu
      generalize number (full d (n-j) n) x = N at hN
      have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hq : (N:ℝ) - 1 ≤ (N.choose 2 : ℝ) := by
        rw [Nat.cast_choose_two]
        rcases Nat.lt_or_ge N 2 with h | h
        · obtain rfl : N = 1 := by omega
          norm_num
        · have : (2:ℝ) ≤ N := by exact_mod_cast h
          nlinarith
      have hc : (0:ℝ) ≤ N.choose 2 := Nat.cast_nonneg _
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, hu, not_true, and_false, ite_false]
      by_cases ht : x ∈ target point d (n-j) n
      · rw [ite_eq_left ht]
        constructor
        · linarith
        · split <;> linarith
      · rw [ite_eq_right ht]
        have hx : x ∈ target false (d+1) (n-j) n := by
          cases point with
          | false => exact absurd hr ht
          | true =>
            have : (real x).rank + d ≠ n-j := ht
            change (real x).rank + (d+1) ≤ n-j
            omega
        rw [ite_eq_left hx]
        constructor <;> linarith
    · rw [hz.mpr hu]
      have : x ∈ (union (full d (n-j) n))ᶜ := hu
      simp only [Set.mem_inter_iff, this, and_true, Nat.cast_zero, sub_zero, sub_self, le_refl,
        true_and, Nat.choose_zero_succ, add_zero]
      split <;> norm_num
  have hl := law_nonneg (m := n-j) (n := n) h0 h1 hδ
  have he : missed point d j n ρ δ - remainder point d j n ρ δ = ∑ x : Draw (n-j) n, law ρ δ x *
      ((if x ∈ target point d (n-j) n ∩ (union (full d (n-j) n))ᶜ then 1 else 0) -
        ((if x ∈ target point d (n-j) n then 1 else 0) - number (full d (n-j) n) x)) := by
    rw [missed, remainder, ← mean_eq hn, pr, pr]
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    exact congrArg₂ _ (sum_congr rfl fun x _ => by congr) rfl
  have ho : overlap d j n ρ δ = ∑ x : Draw (n-j) n, law ρ δ x *
      ((if x ∈ target false (d+1) (n-j) n then 1 else 0) +
        ((number (full d (n-j) n) x).choose 2 : ℝ)) := by
    rw [overlap, pr]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [he, ho]
  exact ⟨sum_nonneg fun x _ => mul_nonneg (hl x) (key x).1,
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x).2 (hl x)⟩

/-- All comparisons with the leading sum along a sequence of laws. -/
theorem ratios (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool) :
    (∀ᶠ n in atTop, 0 < main d j n (ρ n) (δ n)) ∧
    Tendsto (fun n => remainder point d j n (ρ n) (δ n) / main d j n (ρ n) (δ n)) atTop (𝓝 1) ∧
    Tendsto (fun n => overlap d j n (ρ n) (δ n) / main d j n (ρ n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => missed point d j n (ρ n) (δ n) / main d j n (ρ n) (δ n)) atTop (𝓝 1) := by
  obtain ⟨T, hT⟩ := R.bias
  obtain ⟨hm, h1, h2⟩ := relative.sequence hd hj R.zero (Eventually.of_forall fun n => (R.prob n).1)
    ⟨T, Eventually.of_forall hT⟩
  obtain ⟨K, w, hK, hw, -, hz⟩ := overlap_small hd hj T
  have hr : Tendsto (fun n => remainder point d j n (ρ n) (δ n) / main d j n (ρ n) (δ n))
      atTop (𝓝 1) := by
    simp only [remainder_eq]
    cases point
    · exact h1
    · exact h2
  have hb : ∀ᶠ n : ℕ in atTop, 0 ≤ overlap d j n (ρ n) (δ n) / main d j n (ρ n) (δ n) ∧
      overlap d j n (ρ n) (δ n) / main d j n (ρ n) (δ n) ≤ K * (n:ℝ)^(-rate d) := by
    filter_upwards [hz, R.zero.eventually (ge_mem_nhds hw), eventually_ge_atTop 1] with n h h' hn
    obtain ⟨p0, p1, p2⟩ := R.prob n
    obtain ⟨hp, hle⟩ := h _ _ p0 h' (hT n)
    have he := excess (d := d) (j := j) hn p0 p1 p2 point
    exact ⟨div_nonneg (he.1.trans he.2) hp.le,
      (div_le_iff₀ hp).mpr ((overlap_le hn p0 p1 p2).trans hle)⟩
  have hz0 : Tendsto (fun n : ℕ => K * (n:ℝ)^(-rate d)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (rate_pos d)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using ht.const_mul K
  have ho := squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) hz0
  refine ⟨hm, hr, ho, ?_⟩
  have hdiff : Tendsto (fun n => (missed point d j n (ρ n) (δ n) - remainder point d j n (ρ n) (δ n)) /
      main d j n (ρ n) (δ n)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ho
    · filter_upwards [hm, eventually_ge_atTop 1] with n h hn
      obtain ⟨p0, p1, p2⟩ := R.prob n
      exact div_nonneg (excess hn p0 p1 p2 point).1 h.le
    · filter_upwards [hm, eventually_ge_atTop 1] with n h hn
      obtain ⟨p0, p1, p2⟩ := R.prob n
      exact div_le_div_of_nonneg_right (excess hn p0 p1 p2 point).2 h.le
  have := hr.add hdiff
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [← add_div, add_sub_cancel]

theorem ratio_of {a b c : ℕ → ℝ} {l : ℝ} (hm : ∀ᶠ n in atTop, 0 < c n)
    (h : Tendsto (fun n => a n / c n) atTop (𝓝 l)) (h' : Tendsto (fun n => b n / c n) atTop (𝓝 1)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 l) := by
  have := h.div h' one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [hm] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

theorem eventually_pos {a c : ℕ → ℝ} (hm : ∀ᶠ n in atTop, 0 < c n)
    (h : Tendsto (fun n => a n / c n) atTop (𝓝 1)) : ∀ᶠ n in atTop, 0 < a n := by
  filter_upwards [hm, h.eventually (lt_mem_nhds one_half_lt_one)] with n hn hq
  exact (div_pos_iff_of_pos_right hn).mp (by linarith)

/-- Theorem D. -/
theorem sign (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool) :
    (∀ᶠ n in atTop, 0 < missed point d j n (ρ n) (δ n)) ∧
    Tendsto (fun n => overlap d j n (ρ n) (δ n) / missed point d j n (ρ n) (δ n)) atTop (𝓝 0) ∧
    Rate (fun n => missed point d j n (ρ n) (δ n)) ((1/2)^(d+1)) ∧
    Tendsto (fun n => remainder point d j n (ρ n) (δ n) / missed point d j n (ρ n) (δ n))
      atTop (𝓝 1) ∧
    Rate (fun n => remainder point d j n (ρ n) (δ n)) ((1/2)^(d+1)) := by
  obtain ⟨hm, hr, ho, hb⟩ := ratios hd hj R point
  obtain ⟨T, hT⟩ := R.bias
  have hM := main_rate hd hj (fun n => (R.prob n).1) R.zero hT
  exact ⟨eventually_pos hm hb, ratio_of hm ho hb, hM.of_ratio hm hb, ratio_of hm hr hb,
    hM.of_ratio hm hr⟩

/-- Theorem A, the probability. -/
theorem expansion (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |remainder point d j n (ρ n) (δ n)| ^ (1/(n:ℝ)) ≤ (1/2)^(d+1) + ε := by
  obtain ⟨hm, hr, -, -⟩ := ratios hd hj R point
  filter_upwards [eventually_pos hm hr, (sign hd hj R point).2.2.2.2.eventually_lt_const
    (lt_add_of_pos_right _ hε)] with n hn h
  rw [abs_of_pos hn]
  exact h.le

end FiniteMath.Boundary.Expansion.Supp.S
end
