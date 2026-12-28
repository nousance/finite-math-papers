module

public import Review.LostSampleProof.Tail
public import Review.LostRiskProof.Points

@[expose] public section

/-!
# The empirical distribution of reports, compared by split counts
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostSample
open LostTypes LostRisk

section coarse
variable {X R : Type*} [Fintype X] [Fintype R]

/-- The mean of a function of one of several independent draws with their own laws. -/
theorem mixed_one {N : ℕ} {K : Fin N → X → ℝ} (K1 : ∀ i, ∑ x, K i x = 1) (i : Fin N) (g : X → ℝ) :
    ∑ x : Fin N → X, (∏ j, K j (x j)) * g (x i) = ∑ x, K i x * g x := by
  have e (x : Fin N → X) : (∏ j, K j (x j)) * g (x i) =
      ∏ j, K j (x j) * (if j = i then g (x j) else 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i]
    simp
  simp only [e]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin N => univ)
    fun j x => K j x * (if j = i then g x else 1)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, K1]
  · simp

theorem mixed_total {N : ℕ} {K : Fin N → X → ℝ} (K1 : ∀ i, ∑ x, K i x = 1) :
    ∑ x : Fin N → X, ∏ j, K j (x j) = 1 := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum fun _ : Fin N => univ]
  simp [K1]

/-- Conditional means of indicators have smaller empirical errors. -/
theorem coarse_error {P : R → ℝ} (P0 : ∀ r, 0 ≤ P r) {κ : R → X → ℝ} (κ0 : ∀ r x, 0 ≤ κ r x)
    (κ1 : ∀ r, ∑ x, κ r x = 1) {Θ : Type*} [Fintype Θ] [Nonempty Θ] (f : Θ → X → ℝ) {N : ℕ} :
    ∑ d : Fin N → R, draws P d * (⨆ t, |error P (fun r => ∑ x, κ r x * f t x) d|) ≤
      ∑ x : Fin N → X, draws (fun x => ∑ r, P r * κ r x) x *
        (⨆ t, |error (fun x => ∑ r, P r * κ r x) (f t) x|) := by
  have true_mean (t) : ∑ r, P r * ∑ x, κ r x * f t x = ∑ x, (∑ r, P r * κ r x) * f t x := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e (d : Fin N → R) (t) : error P (fun r => ∑ x, κ r x * f t x) d =
      ∑ x : Fin N → X, (∏ i, κ (d i) (x i)) * error (fun x => ∑ r, P r * κ r x) (f t) x := by
    simp only [error, true_mean, mul_sub, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mixed_total fun i => κ1 (d i), one_mul,
      ← Finset.sum_div]
    congr 2
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (mixed_one (fun i => κ1 (d i)) i (f t)).symm
  have b (d : Fin N → R) : (⨆ t, |error P (fun r => ∑ x, κ r x * f t x) d|) ≤
      ∑ x : Fin N → X, (∏ i, κ (d i) (x i)) *
        ⨆ t, |error (fun x => ∑ r, P r * κ r x) (f t) x| := by
    refine ciSup_le fun t => ?_
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have k : 0 ≤ ∏ i, κ (d i) (x i) := Finset.prod_nonneg fun _ _ => κ0 _ _
    rw [abs_mul, abs_of_nonneg k]
    exact mul_le_mul_of_nonneg_left
      (le_sup (fun t => |error (fun x => ∑ r, P r * κ r x) (f t) x|) t) k
  refine (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (b d) (draws_nonneg P0 d)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [draws]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun d _ => Finset.prod_mul_distrib.symm

end coarse

variable {ι : Type*} [Fintype ι]

/-- Counts of the slots in the batches of ⌊n/j⌋ consecutive trials. -/
def table {n : ℕ} (j : ℕ) (x : Fin n → ι) (i : Fin j) (s : ι) : ℕ :=
  (univ.filter fun t : Fin n => t.val / (n/j) = i.val ∧ x t = s).card

/-- Share of the results with report r whose table is at least a. -/
def above' (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (r : Quotient (reportSetoid G n)) (j : ℕ)
    (a : Fin j → ι → Fin (n+1)) : ℝ :=
  ((univ.filter fun x : Fin n → ι => alike G r.out x ∧ ∀ i s, (a i s : ℕ) ≤ table j x i s).card : ℝ) /
    (univ.filter fun x : Fin n → ι => alike G r.out x).card

def discrepancy (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (p q : Quotient (reportSetoid G n) → ℝ) : ℝ :=
  ⨆ j : Fin n, (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
    |∑ r, p r * above' G r (j.val+1) a - ∑ r, q r * above' G r (j.val+1) a|

def frequency {R : Type*} {N : ℕ} (d : Fin N → R) (r : R) : ℝ :=
  ((univ.filter fun i => d i = r).card : ℝ) / N

theorem frequency_sum {R : Type*} [Fintype R] {N : ℕ} (d : Fin N → R) (g : R → ℝ) :
    ∑ r, frequency d r * g r = (∑ i, g (d i)) / N := by
  simp only [frequency, div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← Finset.sum_fiberwise (s := univ) (g := d)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g r) (by simp +contextual), Finset.sum_const, nsmul_eq_mul]

variable {G : Subgroup (Equiv.Perm ι)}

theorem above_mem {n : ℕ} (r : Quotient (reportSetoid G n)) (j : ℕ) (a : Fin j → ι → Fin (n+1)) :
    0 ≤ above' G r j a ∧ above' G r j a ≤ 1 := by
  refine ⟨by unfold above'; positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1

theorem discrepancy_eq (n : ℕ) (P : Quotient (reportSetoid G n) → ℝ) {N : ℕ}
    (d : Fin N → Quotient (reportSetoid G n)) : discrepancy G n (frequency d) P =
      ⨆ j : Fin n, (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
        |error P (fun r => above' G r (j.val+1) a) d| := by
  simp only [discrepancy, frequency_sum, error]

/-- One changed report changes the discrepancy by at most 1/N. -/
theorem discrepancy_change {n : ℕ} (hn : 1 ≤ n) (P : Quotient (reportSetoid G n) → ℝ) {N : ℕ}
    (i : Fin N) (z : Fin N → Quotient (reportSetoid G n)) (x y) :
    discrepancy G n (frequency (Function.update z i x)) P -
      discrepancy G n (frequency (Function.update z i y)) P ≤ 1/N := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have N0 : (0:ℝ) < N := by exact_mod_cast i.pos
  rw [sub_le_iff_le_add', discrepancy_eq, discrepancy_eq]
  refine ciSup_le fun j => ?_
  have sup := le_sup (fun j : Fin n => (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
        |error P (fun r => above' G r (j.val+1) a) (Function.update z i y)|) j
  have one : (⨆ a : Fin (j.val+1) → ι → Fin (n+1),
        |error P (fun r => above' G r (j.val+1) a) (Function.update z i x)|) ≤
      (⨆ a : Fin (j.val+1) → ι → Fin (n+1),
        |error P (fun r => above' G r (j.val+1) a) (Function.update z i y)|) + 1/N := by
    refine ciSup_le fun a => ?_
    have s := le_sup (fun a : Fin (j.val+1) → ι → Fin (n+1) =>
        |error P (fun r => above' G r (j.val+1) a) (Function.update z i y)|) a
    have diff : error P (fun r => above' G r (j.val+1) a) (Function.update z i x) -
        error P (fun r => above' G r (j.val+1) a) (Function.update z i y) =
        (above' G x (j.val+1) a - above' G y (j.val+1) a) / N := by
      have split (w) : ∑ k, above' G (Function.update z i w k) (j.val+1) a =
          above' G w (j.val+1) a + ∑ k ∈ univ.erase i, above' G (z k) (j.val+1) a := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      simp only [error, split]
      ring
    have b : |(above' G x (j.val+1) a - above' G y (j.val+1) a) / N| ≤ 1/N := by
      rw [abs_div, abs_of_pos N0]
      refine div_le_div_of_nonneg_right ?_ N0.le
      have h1 := above_mem x (j.val+1) a
      have h2 := above_mem y (j.val+1) a
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [← diff] at b
    have := abs_sub_abs_le_abs_sub
      (error P (fun r => above' G r (j.val+1) a) (Function.update z i x))
      (error P (fun r => above' G r (j.val+1) a) (Function.update z i y))
    linarith
  have p0 : (0:ℝ) ≤ (1/2)^(j.val+1) := by positivity
  have p1 : (1/2:ℝ)^(j.val+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left one p0
  have h2 := mul_le_mul_of_nonneg_right p1 (by positivity : (0:ℝ) ≤ 1/N)
  linarith

theorem half_sums (n : ℕ) : ∑ j ∈ range n, (1/2:ℝ)^(j+1) * (j+1) ≤ 2 := by
  have h : ∀ n : ℕ, ∑ j ∈ range n, (1/2:ℝ)^(j+1) * (j+1) = 2 - (n+2) * (1/2)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rw [h]
  have : (0:ℝ) ≤ (n+2) * (1/2)^n := by positivity
  linarith

/-- The mean discrepancy. -/
theorem mean_discrepancy [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) {P : Quotient (reportSetoid G n) → ℝ}
    (P0 : ∀ r, 0 ≤ P r) (P1 : ∑ r, P r = 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ d : Fin N → Quotient (reportSetoid G n), draws P d * discrepancy G n (frequency d) P ≤
      184 * Fintype.card ι / √N := by
  have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- a uniform result with the given report
  let κ (r : Quotient (reportSetoid G n)) (x : Fin n → ι) : ℝ :=
    if alike G r.out x then 1 / ((univ.filter fun x : Fin n → ι => alike G r.out x).card : ℝ) else 0
  have sp (r : Quotient (reportSetoid G n)) :
      (0:ℝ) < (univ.filter fun x : Fin n → ι => alike G r.out x).card := by
    exact_mod_cast size_pos G r.out
  have κ0 (r x) : 0 ≤ κ r x := by
    simp only [κ]
    split_ifs
    · exact (one_div_pos.mpr (sp r)).le
    · exact le_rfl
  have κ1 (r) : ∑ x, κ r x = 1 := by
    simp only [κ]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (sp r).ne'
  let Q (x : Fin n → ι) : ℝ := ∑ r, P r * κ r x
  have Q0 (x) : 0 ≤ Q x := Finset.sum_nonneg fun r _ => mul_nonneg (P0 r) (κ0 r x)
  have Q1 : ∑ x, Q x = 1 := by
    simp only [Q]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, κ1, mul_one, P1]
  have level (j : ℕ) : ∑ d : Fin N → Quotient (reportSetoid G n), draws P d *
      (⨆ a : Fin (j+1) → ι → Fin (n+1), |error P (fun r => above' G r (j+1) a) d|) ≤
        92 * ((j+1) * Fintype.card ι) / √N := by
    have ab (a : Fin (j+1) → ι → Fin (n+1)) (r) : above' G r (j+1) a = ∑ x, κ r x *
        (if ∀ c : Fin (j+1) × ι, (a c.1 c.2 : ℕ) ≤ table (j+1) x c.1 c.2 then 1 else 0) := by
      simp only [above', κ, mul_ite, mul_one, mul_zero, ← ite_and, Prod.forall]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 3
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    simp only [ab]
    refine (coarse_error P0 κ0 κ1 (fun (a : Fin (j+1) → ι → Fin (n+1)) x =>
      if ∀ c : Fin (j+1) × ι, (a c.1 c.2 : ℕ) ≤ table (j+1) x c.1 c.2 then (1:ℝ) else 0)).trans ?_
    refine (orthants Q0 Q1 (C := Fin (j+1) × ι) (fun x c => table (j+1) x c.1 c.2)
      (fun (a : Fin (j+1) → ι → Fin (n+1)) c => (a c.1 c.2 : ℕ)) hN).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rfl
  have nn (d : Fin N → Quotient (reportSetoid G n)) (j : Fin n) :
      0 ≤ (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
        |error P (fun r => above' G r (j.val+1) a) d| :=
    mul_nonneg (by positivity) (sup_nonneg _)
  calc _ ≤ ∑ d : Fin N → Quotient (reportSetoid G n), draws P d * ∑ j : Fin n,
        ((1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
          |error P (fun r => above' G r (j.val+1) a) d|) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (draws_nonneg P0 d)
        rw [discrepancy_eq]
        exact ciSup_le fun j => Finset.single_le_sum (fun j _ => nn d j) (Finset.mem_univ j)
    _ = ∑ j : Fin n, (1/2:ℝ)^(j.val+1) * ∑ d : Fin N → Quotient (reportSetoid G n), draws P d *
          ⨆ a : Fin (j.val+1) → ι → Fin (n+1), |error P (fun r => above' G r (j.val+1) a) d| := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j : Fin n, (1/2:ℝ)^(j.val+1) * (92 * ((j.val+1) * Fintype.card ι) / √N) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (level j) (by positivity)
    _ = 92 * Fintype.card ι / √N * ∑ j ∈ range n, (1/2:ℝ)^(j+1) * (j+1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^(j+1) * (j+1)) n, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 92 * Fintype.card ι / √N * 2 :=
        mul_le_mul_of_nonneg_left (half_sums n) (by positivity)
    _ = _ := by ring

/-- Mean and tail of the discrepancy between the frequencies of N reports and their law. -/
theorem empirical (m : ℕ) (hm : 2 ≤ m) : ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n N : ℕ), 1 ≤ n → 1 ≤ N →
    ∀ (μ : Measure (Types (LostLabels.renamings c))), IsProbabilityMeasure μ →
    ∑ d : Fin N → Quotient (reportSetoid (LostLabels.renamings c) n),
      (∏ i, ∫ t, chance _ (d i).out t ∂μ) * discrepancy _ n (frequency d)
        (fun r => ∫ t, chance _ r.out t ∂μ) ≤ C / √N ∧
    ∀ t : ℝ, 0 < t →
      ∑ d : Fin N → Quotient (reportSetoid (LostLabels.renamings c) n) with
        ∑ d : Fin N → Quotient (reportSetoid (LostLabels.renamings c) n),
          (∏ i, ∫ t, chance _ (d i).out t ∂μ) * discrepancy _ n (frequency d)
            (fun r => ∫ t, chance _ r.out t ∂μ) + t <
          discrepancy _ n (frequency d) (fun r => ∫ t, chance _ r.out t ∂μ),
        (∏ i, ∫ t, chance _ (d i).out t ∂μ) ≤ Real.exp (-2 * N * t^2) := by
  refine ⟨184 * m, fun c n N hn hN μ pμ => ?_⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have P0 (r : Quotient (reportSetoid (LostLabels.renamings c) n)) :
    0 ≤ ∫ t, chance _ r.out t ∂μ := report_nonneg μ r.out
  have P1 := report_total (G := LostLabels.renamings c) n μ
  refine ⟨?_, fun t ht => ?_⟩
  · have := mean_discrepancy hn P0 P1 hN
    rwa [Fintype.card_fin] at this
  · exact tail P0 P1 hN _ (discrepancy_change hn _) ht

end LostSample
