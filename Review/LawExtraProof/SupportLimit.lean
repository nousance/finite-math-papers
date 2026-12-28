module

public import FiniteMath.FiniteLaw.Moving.Final
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! A letter of small mass appears while a sign symmetry breaks: the coefficient of the equality term. -/

noncomputable section
namespace FiniteMath.LawSupport
open Finset Filter
open scoped Classical Topology

def letters : Fin 4 → ℂ := ![0, 1, -1, 2]

def masses (b u v : ℝ) : Fin 4 → ℝ := ![b, (1 - b - u) / 2 + v, (1 - b - u) / 2 - v, u]

theorem letters_injective : Function.Injective letters := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [letters] at h ⊢ <;> norm_num [Complex.ext_iff] at h

/-! ## The probabilities of the patterns -/

open JSS.Moving

theorem atom_eq (m : Fin 4 → ℝ) (y : ℂ) : atom letters m y =
    (if 0 = y then m 0 else 0) + (if 1 = y then m 1 else 0) + (if -1 = y then m 2 else 0) +
      if 2 = y then m 3 else 0 := by
  rw [atom, Fin.sum_univ_four]
  rfl

theorem atom_zero (m : Fin 4 → ℝ) : atom letters m 0 = m 0 := by
  rw [atom_eq]; norm_num

theorem atom_one (m : Fin 4 → ℝ) : atom letters m 1 = m 1 := by
  rw [atom_eq]; norm_num [Complex.ext_iff]

theorem atom_neg_one (m : Fin 4 → ℝ) : atom letters m (-1) = m 2 := by
  rw [atom_eq]; norm_num [Complex.ext_iff]

theorem atom_two (m : Fin 4 → ℝ) : atom letters m 2 = m 3 := by
  rw [atom_eq]; norm_num [Complex.ext_iff]

theorem atom_neg_two (m : Fin 4 → ℝ) : atom letters m (-2) = 0 := by
  rw [atom_eq]; norm_num [Complex.ext_iff]

theorem atom_other {m : Fin 4 → ℝ} (h3 : m 3 = 0) {y : ℂ} (h0 : y ≠ 0) (h1 : y ≠ 1) (h2 : y ≠ -1) :
    atom letters m y = 0 := by
  rw [atom_eq, h3, ite_eq_right h0.symm, ite_eq_right h1.symm, ite_eq_right h2.symm]
  simp

variable {k : ℕ}

theorem pattern_eq (m : Fin 4 → ℝ) (g : Fin k → ratios letters) : pattern letters m g =
    m 0 ^ (k + 1) + m 1 * ∏ i, atom letters m (g i) + m 2 * ∏ i, atom letters m (-(g i : ℂ)) +
      m 3 * ∏ i, atom letters m ((g i : ℂ) * 2) := by
  have h0 : letters 0 = 0 := rfl
  have h1 : letters 1 = 1 := rfl
  have h2 : letters 2 = -1 := rfl
  have h3 : letters 3 = 2 := rfl
  rw [pattern, Fin.sum_univ_four]
  simp only [h0, h1, h2, h3, mul_zero, mul_one, mul_neg, atom_zero, prod_const, card_univ, Fintype.card_fin]
  rw [pow_succ']

def negatives (g : Fin k → ratios letters) : Finset (Fin k) := {i | (g i : ℂ) = -1}

def signs (g : Fin k → ratios letters) : Prop := ∀ i, (g i : ℂ) = 1 ∨ (g i : ℂ) = -1

theorem prod_two (g : Fin k → ratios letters) (x y : ℝ) :
    ∏ i, (if (g i : ℂ) = -1 then x else y) = x ^ #(negatives g) * y ^ (k - #(negatives g)) := by
  rw [prod_ite, prod_const, prod_const]
  congr 2
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => (g i : ℂ) = -1)
  rw [card_univ, Fintype.card_fin] at h
  unfold negatives
  omega

theorem pattern_signs (m : Fin 4 → ℝ) {g : Fin k → ratios letters} (hg : signs g) :
    pattern letters m g = m 0 ^ (k + 1) + m 1 * (m 2 ^ #(negatives g) * m 1 ^ (k - #(negatives g))) +
      m 2 * (m 1 ^ #(negatives g) * m 2 ^ (k - #(negatives g))) +
      m 3 * (0 ^ #(negatives g) * m 3 ^ (k - #(negatives g))) := by
  have hne : (1 : ℂ) ≠ -1 := by norm_num [Complex.ext_iff]
  rw [pattern_eq, ← prod_two, ← prod_two, ← prod_two]
  congr 1
  · congr 1
    · congr 2
      refine prod_congr rfl fun i _ => ?_
      rcases hg i with h | h
      · rw [h, ite_eq_right hne, atom_one]
      · rw [h, ite_eq_left rfl, atom_neg_one]
    · congr 1
      refine prod_congr rfl fun i _ => ?_
      rcases hg i with h | h
      · rw [h, ite_eq_right hne, atom_neg_one]
      · rw [h, ite_eq_left rfl, neg_neg, atom_one]
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    rcases hg i with h | h
    · rw [h, ite_eq_right hne, one_mul, atom_two]
    · rw [h, ite_eq_left rfl, neg_one_mul, atom_neg_two]

/-- At the limit law every pattern with another ratio needs all entries to be zero. -/
theorem pattern_other {m : Fin 4 → ℝ} (h3 : m 3 = 0) {g : Fin k → ratios letters} (hg : ¬signs g) :
    pattern letters m g = m 0 ^ (k + 1) := by
  unfold signs at hg
  push Not at hg
  obtain ⟨i, h1, h2⟩ := hg
  have h0 : (g i : ℂ) ≠ 0 := fun h => excludes_zero letters (h ▸ (g i).2)
  rw [pattern_eq, h3, prod_eq_zero (mem_univ i) (atom_other h3 h0 h1 h2),
    prod_eq_zero (mem_univ i) (atom_other h3 (neg_ne_zero.2 h0) (fun h => h2 (by rw [← h, neg_neg]))
      fun h => h1 (neg_injective h))]
  ring

/-- The loss of a sign pattern against equality. -/
theorem loss_eq (m : Fin 4 → ℝ) {j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    ∑ x, m x ^ (k + 1) - (m 0 ^ (k + 1) + m 1 * (m 2 ^ j * m 1 ^ (k - j)) +
      m 2 * (m 1 ^ j * m 2 ^ (k - j)) + m 3 * (0 ^ j * m 3 ^ (k - j))) =
    m 3 ^ (k + 1) + (m 1 - m 2) ^ 2 * ((∑ i ∈ range (k + 1 - j), m 1 ^ i * m 2 ^ (k + 1 - j - 1 - i)) *
      ∑ i ∈ range j, m 1 ^ i * m 2 ^ (j - 1 - i)) := by
  have e1 := (Commute.all (m 1) (m 2)).geom_sum₂_mul (k + 1 - j)
  have e2 := (Commute.all (m 1) (m 2)).geom_sum₂_mul j
  have h : (m 1 - m 2) ^ 2 * ((∑ i ∈ range (k + 1 - j), m 1 ^ i * m 2 ^ (k + 1 - j - 1 - i)) *
      ∑ i ∈ range j, m 1 ^ i * m 2 ^ (j - 1 - i)) =
      (m 1 ^ (k + 1 - j) - m 2 ^ (k + 1 - j)) * (m 1 ^ j - m 2 ^ j) := by
    rw [← e1, ← e2]
    ring
  rw [h, Fin.sum_univ_four, zero_pow hj.ne']
  have p (x : ℝ) : x ^ (k + 1) = x ^ (k + 1 - j) * x ^ j := by
    rw [← pow_add]
    congr 1
    omega
  have q (x : ℝ) : x ^ (k + 1 - j) = x * x ^ (k - j) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [p (m 1), p (m 2), q (m 1), q (m 2)]
  ring

/-! ## The limit law -/

section Limit

variable {b t w : ℝ} {u v : ℕ → ℝ}

theorem v_tendsto (hv : Tendsto (fun n : ℕ => n * v n ^ 2) atTop (𝓝 t)) : Tendsto v atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * (n * v n ^ 2)) atTop (𝓝 (0 * t)) :=
    tendsto_one_div_atTop_nhds_zero_nat.mul hv
  rw [zero_mul] at h
  have h2 : Tendsto (fun n => v n ^ 2) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h3 := h2.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
  exact (tendsto_zero_iff_abs_tendsto_zero v).2 h3

theorem u_tendsto (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hw : Tendsto (fun n : ℕ => n * u n ^ (k + 1)) atTop (𝓝 w)) : Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * (n * u n ^ (k + 1))) atTop (𝓝 (0 * w)) :=
    tendsto_one_div_atTop_nhds_zero_nat.mul hw
  rw [zero_mul] at h
  have h2 : Tendsto (fun n => u n ^ (k + 1)) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Metric.tendsto_atTop] at h2 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h2 (ε ^ (k + 1)) (by positivity)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hu
  refine ⟨max N N', fun n hn => ?_⟩
  have h3 := hN n (le_trans (le_max_left _ _) hn)
  have h4 := hN' n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h4 _)] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h4]
  exact lt_of_pow_lt_pow_left₀ _ hε.le h3

theorem masses_tendsto (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) (b : ℝ) :
    Tendsto (fun n => masses b (u n) (v n)) atTop (𝓝 (masses b 0 0)) := by
  rw [tendsto_pi_nhds]
  have h1 : Tendsto (fun n => (1 - b - u n) / 2) atTop (𝓝 ((1 - b - 0) / 2)) :=
    (hu.const_sub _).div_const 2
  intro x
  fin_cases x
  · exact tendsto_const_nhds
  · exact h1.add hv
  · exact h1.sub hv
  · exact hu

def total (b : ℝ) (k : ℕ) : ℝ := b ^ (k + 1) + 2 * ((1 - b) / 2) ^ (k + 1)

theorem sum_limit (b : ℝ) (k : ℕ) : ∑ x, masses b 0 0 x ^ (k + 1) = total b k := by
  rw [Fin.sum_univ_four]
  simp only [masses, total, Matrix.cons_val]
  ring_nf

def rate (b t w : ℝ) (k j : ℕ) : ℝ :=
  if j = 0 then 1 else Real.exp (-(w + 4 * ((1 - b) / 2) ^ (k - 1) * j * (k + 1 - j) * t) / total b k)

theorem geom_tendsto {m : ℕ → Fin 4 → ℝ} {l : Fin 4 → ℝ} (hm : Tendsto m atTop (𝓝 l)) (h : l 1 = l 2)
    (j : ℕ) : Tendsto (fun n => ∑ i ∈ range j, m n 1 ^ i * m n 2 ^ (j - 1 - i)) atTop
      (𝓝 (j * l 1 ^ (j - 1))) := by
  have h1 := tendsto_pi_nhds.1 hm 1
  have h2 := tendsto_pi_nhds.1 hm 2
  have h3 : Tendsto (fun n => ∑ i ∈ range j, m n 1 ^ i * m n 2 ^ (j - 1 - i)) atTop
      (𝓝 (∑ i ∈ range j, l 1 ^ i * l 2 ^ (j - 1 - i))) :=
    tendsto_finsetSum _ fun i _ => (h1.pow i).mul (h2.pow (j - 1 - i))
  convert h3 using 2
  rw [← h, geom_sum₂_self]

/-- One sign pattern, relative to equality. -/
theorem sign_ratio (hb : 0 < b) (hb' : b < 1) (hu : Tendsto u atTop (𝓝 0)) (hv0 : Tendsto v atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => n * v n ^ 2) atTop (𝓝 t))
    (hw : Tendsto (fun n : ℕ => n * u n ^ (k + 1)) atTop (𝓝 w)) {g : Fin k → ratios letters} (hg : signs g) :
    Tendsto (fun n : ℕ => (pattern letters (masses b (u n) (v n)) g /
      ∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n) atTop (𝓝 (rate b t w k #(negatives g))) := by
  have hm := masses_tendsto hu hv0 b
  have hC : 0 < total b k := by
    have : 0 < (1 - b) / 2 := by linarith
    unfold total
    positivity
  have hc : Tendsto (fun n => ∑ x, masses b (u n) (v n) x ^ (k + 1)) atTop (𝓝 (total b k)) := by
    rw [← sum_limit]
    exact tendsto_finsetSum _ fun x _ => (tendsto_pi_nhds.1 hm x).pow _
  have hcpos := hc.eventually (lt_mem_nhds hC)
  set j := #(negatives g) with hj
  have hjk : j ≤ k := by simpa using (negatives g).card_le_univ
  by_cases h0 : j = 0
  · have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) = (pattern letters (masses b (u n) (v n)) g /
        ∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n := by
      filter_upwards [hcpos] with n hn
      have : pattern letters (masses b (u n) (v n)) g = ∑ x, masses b (u n) (v n) x ^ (k + 1) := by
        rw [pattern_signs _ hg, ← hj, h0, Fin.sum_univ_four]
        simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ']
      rw [this, div_self hn.ne', one_pow]
    rw [rate, ite_eq_left h0]
    exact tendsto_const_nhds.congr' h1
  · have hjpos : 0 < j := Nat.pos_of_ne_zero h0
    have hlim : masses b 0 0 1 = masses b 0 0 2 := by simp [masses]
    have hval : masses b 0 0 1 = (1 - b) / 2 := by simp [masses]
    have hS := (geom_tendsto hm hlim (k + 1 - j)).mul (geom_tendsto hm hlim j)
    have hloss : Tendsto (fun n : ℕ => (n : ℝ) * (∑ x, masses b (u n) (v n) x ^ (k + 1) -
        pattern letters (masses b (u n) (v n)) g)) atTop
        (𝓝 (w + 4 * t * ((((k + 1 - j : ℕ) : ℝ) * masses b 0 0 1 ^ (k + 1 - j - 1)) *
          (j * masses b 0 0 1 ^ (j - 1))))) := by
      refine (hw.add ((hv.const_mul 4).mul hS)).congr fun n => ?_
      rw [pattern_signs _ hg, ← hj, loss_eq _ hjpos hjk]
      have h3 : masses b (u n) (v n) 3 = u n := rfl
      have h12 : masses b (u n) (v n) 1 - masses b (u n) (v n) 2 = 2 * v n := by
        change ((1 - b - u n) / 2 + v n) - ((1 - b - u n) / 2 - v n) = _
        ring
      rw [h3, h12]
      ring
    have hx : Tendsto (fun n : ℕ => (n : ℝ) * (-(∑ x, masses b (u n) (v n) x ^ (k + 1) -
        pattern letters (masses b (u n) (v n)) g) / ∑ x, masses b (u n) (v n) x ^ (k + 1))) atTop
        (𝓝 (-(w + 4 * ((1 - b) / 2) ^ (k - 1) * j * (k + 1 - j) * t) / total b k)) := by
      have h1 := (hloss.neg).div hc hC.ne'
      have h2 : w + 4 * t * ((((k + 1 - j : ℕ) : ℝ) * masses b 0 0 1 ^ (k + 1 - j - 1)) *
          (j * masses b 0 0 1 ^ (j - 1))) = w + 4 * ((1 - b) / 2) ^ (k - 1) * j * (k + 1 - j) * t := by
        have h4 : (1 - b) / 2 * ((1 - b) / 2) ^ (k - 1) = (1 - b) / 2 * ((1 - b) / 2) ^ (k - 1) := rfl
        have h5 : ((1 - b) / 2) ^ (k - 1) = ((1 - b) / 2) ^ (k + 1 - j - 1) * ((1 - b) / 2) ^ (j - 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hval, h5, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h2] at h1
      refine h1.congr fun n => ?_
      simp only [Pi.div_apply]
      ring
    have hexp := Real.tendsto_one_add_pow_exp_of_tendsto hx
    rw [rate, ite_eq_right h0]
    refine hexp.congr' ?_
    filter_upwards [hcpos] with n hn
    congr 1
    field_simp
    ring

/-- Any other pattern is exponentially smaller. -/
theorem other_ratio (hb : 0 < b) (hb' : b < 1) (hu : Tendsto u atTop (𝓝 0)) (hv0 : Tendsto v atTop (𝓝 0))
    (hlaw : ∀ᶠ n in atTop, ∀ x, 0 ≤ masses b (u n) (v n) x) {g : Fin k → ratios letters} (hg : ¬signs g) :
    Tendsto (fun n : ℕ => (pattern letters (masses b (u n) (v n)) g /
      ∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n) atTop (𝓝 0) := by
  have hm := masses_tendsto hu hv0 b
  have ha : 0 < (1 - b) / 2 := by linarith
  have hC : 0 < total b k := by
    unfold total
    positivity
  have hc : Tendsto (fun n => ∑ x, masses b (u n) (v n) x ^ (k + 1)) atTop (𝓝 (total b k)) := by
    rw [← sum_limit]
    exact tendsto_finsetSum _ fun x _ => (tendsto_pi_nhds.1 hm x).pow _
  have hat (y : ℂ) : Tendsto (fun n => atom letters (masses b (u n) (v n)) y) atTop
      (𝓝 (atom letters (masses b 0 0) y)) :=
    tendsto_finsetSum _ fun x _ => by
      by_cases h : letters x = y
      · simp only [h, ite_true]; exact tendsto_pi_nhds.1 hm x
      · simp only [h, ite_false]; exact tendsto_const_nhds
  have hp : Tendsto (fun n => pattern letters (masses b (u n) (v n)) g) atTop
      (𝓝 (pattern letters (masses b 0 0) g)) :=
    tendsto_finsetSum _ fun x _ => (tendsto_pi_nhds.1 hm x).mul (tendsto_finsetProd _ fun i _ => hat _)
  rw [pattern_other (by simp [masses]) hg] at hp
  have h0 : masses b 0 0 0 = b := rfl
  rw [h0] at hp
  have hq := hp.div hc hC.ne'
  have hlt : b ^ (k + 1) / total b k < 1 := by
    rw [div_lt_one hC]
    unfold total
    have : 0 < 2 * ((1 - b) / 2) ^ (k + 1) := by positivity
    linarith
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hr0 : 0 ≤ r := le_trans (by positivity) hr1.le
  refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr2)
  · filter_upwards [hlaw] with n hn
    refine pow_nonneg (div_nonneg ?_ (sum_nonneg fun x _ => pow_nonneg (hn x) _)) _
    exact sum_nonneg fun x _ => mul_nonneg (hn x) (prod_nonneg fun i _ => sum_nonneg fun y _ => by
      split_ifs
      · exact hn y
      · exact le_rfl)
  · filter_upwards [hlaw, hq.eventually (gt_mem_nhds hr1)] with n hn hlt
    refine pow_le_pow_left₀ (div_nonneg ?_ (sum_nonneg fun x _ => pow_nonneg (hn x) _)) hlt.le n
    exact sum_nonneg fun x _ => mul_nonneg (hn x) (prod_nonneg fun i _ => sum_nonneg fun y _ => by
      split_ifs
      · exact hn y
      · exact le_rfl)

/-! ## The sum over the patterns -/

theorem one_mem : (1 : ℂ) ∈ ratios letters := mem_ratios.2 ⟨1, 1, by simp [letters], by simp [letters], by simp [letters]⟩

theorem neg_one_mem : (-1 : ℂ) ∈ ratios letters :=
  mem_ratios.2 ⟨2, 1, by simp [letters], by simp [letters], by simp [letters]⟩

theorem sum_patterns (f : ℕ → ℝ) :
    ∑ g : Fin k → ratios letters, (if signs g then f #(negatives g) else 0) =
      f 0 + ∑ j ∈ Icc 1 k, (k.choose j : ℝ) * f j := by
  let e : Finset (Fin k) → Fin k → ratios letters :=
    fun S i => if i ∈ S then ⟨-1, neg_one_mem⟩ else ⟨1, one_mem⟩
  have hne : (1 : ℂ) ≠ -1 := by norm_num [Complex.ext_iff]
  have hneg (S : Finset (Fin k)) : negatives (e S) = S := by
    ext i
    rw [negatives, mem_filter]
    by_cases h : i ∈ S
    · simp [e, h]
    · simp [e, h, hne]
  have hsign (S : Finset (Fin k)) : signs (e S) := by
    intro i
    by_cases h : i ∈ S
    · exact Or.inr (by simp [e, h])
    · exact Or.inl (by simp [e, h])
  have h1 : ∑ S ∈ (univ : Finset (Fin k)).powerset, f #S =
      ∑ g : Fin k → ratios letters, (if signs g then f #(negatives g) else 0) := by
    refine sum_of_injOn e ?_ (fun _ _ => mem_coe.2 (mem_univ _)) ?_ ?_
    · intro S _ T _ h
      rw [← hneg S, ← hneg T]
      exact congrArg negatives h
    · intro g _ hg
      refine ite_eq_right fun h => hg ⟨negatives g, by simp, ?_⟩
      funext i
      refine Subtype.ext ?_
      by_cases hi : (g i : ℂ) = -1
      · have : i ∈ negatives g := mem_filter.2 ⟨mem_univ _, hi⟩
        simp [e, this, hi]
      · have h2 : i ∉ negatives g := fun h => hi (mem_filter.1 h).2
        simp [e, h2, (h i).resolve_right hi]
    · intro S _
      rw [ite_eq_left (hsign S), hneg]
  rw [← h1, sum_powerset_apply_card, card_univ, Fintype.card_fin, sum_range_succ']
  simp only [nsmul_eq_mul, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [add_comm]
  congr 1
  rw [← Finset.sum_image (f := fun j => (k.choose j : ℝ) * f j) (g := fun j => j + 1)
    (fun _ _ _ _ h => Nat.succ_injective h)]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_image, mem_range, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩

/-! ## The limit -/

theorem choose_ratio (k : ℕ) {n : ℕ} (hn : k + 1 ≤ n) :
    (n.choose k : ℝ) / n.choose (k + 1) ≤ k + 1 := by
  have h1 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hn
  rw [div_le_iff₀ h1]
  have h2 := Nat.choose_succ_right_eq n k
  have h3 : n.choose k ≤ n.choose k * (n - k) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : n.choose k ≤ (k + 1) * n.choose (k + 1) := by rw [mul_comm, h2]; exact h3
  exact_mod_cast h4

theorem leading_limit (hk : 0 < k) (hb : 0 < b) (hb' : b < 1 / 3) (hu0 : ∀ᶠ n in atTop, 0 ≤ u n)
    (hv : Tendsto (fun n : ℕ => n * v n ^ 2) atTop (𝓝 t))
    (hw : Tendsto (fun n : ℕ => n * u n ^ (k + 1)) atTop (𝓝 w)) (P : ℕ → ℝ)
    (hP : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, |P n - leading letters (masses b (u n) (v n)) k n| ≤
      JSS.Exact.base letters (masses b (u n) (v n)) k ^ n * Real.exp (-γ * n)) :
    Tendsto (fun n : ℕ => P n / (2 * (n.choose (k + 1) : ℝ) *
      (∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n)) atTop
      (𝓝 (1 + ∑ j ∈ Icc 1 k, (k.choose j : ℝ) * Real.exp (-(w + 4 * ((1 - b) / 2) ^ (k - 1) * j *
        (k + 1 - j) * t) / total b k))) := by
  have hu := u_tendsto hu0 hw
  have hv0 := v_tendsto hv
  have hb1 : b < 1 := by linarith
  have ha : 0 < (1 - b) / 2 := by linarith
  have hm := masses_tendsto hu hv0 b
  have hC : 0 < total b k := by unfold total; positivity
  have hc : Tendsto (fun n => ∑ x, masses b (u n) (v n) x ^ (k + 1)) atTop (𝓝 (total b k)) := by
    rw [← sum_limit]
    exact tendsto_finsetSum _ fun x _ => (tendsto_pi_nhds.1 hm x).pow _
  have hpos : ∀ᶠ n in atTop, ∀ x, 0 ≤ masses b (u n) (v n) x := by
    have h1 := (tendsto_pi_nhds.1 hm 1).eventually (lt_mem_nhds (show 0 < masses b 0 0 1 by
      simp only [masses, Matrix.cons_val]; linarith))
    have h2 := (tendsto_pi_nhds.1 hm 2).eventually (lt_mem_nhds (show 0 < masses b 0 0 2 by
      simp only [masses, Matrix.cons_val]; linarith))
    filter_upwards [h1, h2, hu0] with n h1 h2 h3 x
    fin_cases x
    · exact hb.le
    · exact h1.le
    · exact h2.le
    · exact h3
  -- the patterns
  have hsum : Tendsto (fun n : ℕ => ∑ g : Fin k → ratios letters, (pattern letters (masses b (u n) (v n)) g /
      ∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n) atTop
      (𝓝 (∑ g : Fin k → ratios letters, if signs g then rate b t w k #(negatives g) else 0)) := by
    refine tendsto_finsetSum _ fun g _ => ?_
    split_ifs with hg
    · exact sign_ratio hb hb1 hu hv0 hv hw hg
    · exact other_ratio hb hb1 hu hv0 hpos hg
  rw [sum_patterns] at hsum
  -- the zero rows
  have hbC : b ^ k < total b k := by
    have h1 : b ^ k < ((1 - b) / 2) ^ k := pow_lt_pow_left₀ (by linarith) hb.le hk.ne'
    have h2 : total b k = b * b ^ k + (1 - b) * ((1 - b) / 2) ^ k := by unfold total; ring
    rw [h2]
    nlinarith
  obtain ⟨M, hM1, hM2⟩ := exists_between hbC
  have hM0 : 0 < M := lt_trans (by positivity) hM1
  have hbig := hc.eventually (lt_mem_nhds hM2)
  have hzero : Tendsto (fun n : ℕ => (n.choose k : ℝ) / n.choose (k + 1) *
      (b ^ k / ∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (k + 1 : ℝ) * (b ^ k / M) ^ n) atTop (𝓝 ((k + 1) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hM0).2 hM1)).const_mul _
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hbig] with n hn
      have : 0 < ∑ x, masses b (u n) (v n) x ^ (k + 1) := hM0.trans hn
      positivity
    · filter_upwards [hbig, eventually_ge_atTop (k + 1)] with n hn hkn
      have h2 : 0 < ∑ x, masses b (u n) (v n) x ^ (k + 1) := hM0.trans hn
      have h3 := choose_ratio k hkn
      gcongr
  -- the error
  obtain ⟨γ, hγ, herr⟩ := hP
  have hrest : Tendsto (fun n : ℕ => (P n - leading letters (masses b (u n) (v n)) k n) /
      (2 * (n.choose (k + 1) : ℝ) * (∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-γ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [herr, hbig, eventually_ge_atTop (k + 1)] with n hn hbn hkn
    have h2 : 0 < ∑ x, masses b (u n) (v n) x ^ (k + 1) := hM0.trans hbn
    have h3 : (1 : ℝ) ≤ n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hkn
    have h4 : JSS.Exact.base letters (masses b (u n) (v n)) k = ∑ x, masses b (u n) (v n) x ^ (k + 1) := by
      have h5 : (∑ i, if letters i = 0 then masses b (u n) (v n) i else 0) = b := atom_zero _
      unfold JSS.Exact.base
      rw [h5]
      exact max_eq_right (hM1.trans hbn).le
    rw [h4] at hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (n.choose (k + 1) : ℝ) *
      (∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n), div_le_iff₀ (by positivity)]
    have h6 : Real.exp (-γ * n) = Real.exp (-γ) ^ n := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [h6] at hn
    refine hn.trans ?_
    have h7 : 0 < (∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n * Real.exp (-γ) ^ n := by positivity
    nlinarith
  have hall := (hzero.add hsum).add hrest
  have hlim : (0 : ℝ) + (rate b t w k 0 + ∑ j ∈ Icc 1 k, (k.choose j : ℝ) * rate b t w k j) + 0 =
      1 + ∑ j ∈ Icc 1 k, (k.choose j : ℝ) * Real.exp (-(w + 4 * ((1 - b) / 2) ^ (k - 1) * j *
        (k + 1 - j) * t) / total b k) := by
    rw [zero_add, add_zero, rate, ite_eq_left rfl]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [rate, ite_eq_right (by have := (mem_Icc.1 hj).1; omega)]
  rw [hlim] at hall
  refine hall.congr' ?_
  filter_upwards [hbig, eventually_ge_atTop (k + 1)] with n hbn hkn
  have h2 : 0 < ∑ x, masses b (u n) (v n) x ^ (k + 1) := hM0.trans hbn
  have h3 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hkn
  have h5 : atom letters (masses b (u n) (v n)) 0 = b := atom_zero _
  simp only [div_pow]
  rw [← sum_div]
  unfold leading
  rw [h5]
  field_simp
  ring

theorem two_ways (hk : 0 < k) (hb : 0 < b) (hb' : b < 1 / 3) (hu0 : ∀ᶠ n in atTop, 0 ≤ u n)
    (hv : Tendsto (fun n : ℕ => n * v n ^ 2) atTop (𝓝 t))
    (hw : Tendsto (fun n : ℕ => n * u n ^ (k + 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => JSS.Exact.tail letters (masses b (u n) (v n)) k n / (2 * (n.choose (k + 1) : ℝ) *
      (∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n)) atTop
      (𝓝 (1 + ∑ j ∈ Icc 1 k, (k.choose j : ℝ) * Real.exp (-(w + 4 * ((1 - b) / 2) ^ (k - 1) * j *
        (k + 1 - j) * t) / total b k))) ∧
    Tendsto (fun n : ℕ => JSS.Exact.mass letters (masses b (u n) (v n)) k n / (2 * (n.choose (k + 1) : ℝ) *
      (∑ x, masses b (u n) (v n) x ^ (k + 1)) ^ n)) atTop
      (𝓝 (1 + ∑ j ∈ Icc 1 k, (k.choose j : ℝ) * Real.exp (-(w + 4 * ((1 - b) / 2) ^ (k - 1) * j *
        (k + 1 - j) * t) / total b k))) := by
  have hu := u_tendsto hu0 hw
  have hv0 := v_tendsto hv
  have hm := masses_tendsto hu hv0 b
  have hsum (x y : ℝ) : ∑ i, masses b x y i = 1 := by
    rw [Fin.sum_univ_four]
    simp only [masses, Matrix.cons_val]
    ring
  have hlaw0 : Law (masses b 0 0) := by
    refine ⟨fun x => ?_, hsum 0 0⟩
    fin_cases x <;> simp only [masses, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hne : Unequal (masses b 0 0) := by
    refine ⟨0, 1, hb, ?_, ?_⟩
    · simp only [masses, Matrix.cons_val]; linarith
    · simp only [masses, Matrix.cons_val]; intro h; linarith
  obtain ⟨γ, hγ, N, hN⟩ := local_window letters letters_injective hk hlaw0 hne
  have hpos : ∀ᶠ n in atTop, Law (masses b (u n) (v n)) := by
    have h1 := (tendsto_pi_nhds.1 hm 1).eventually (lt_mem_nhds (show 0 < masses b 0 0 1 by
      simp only [masses, Matrix.cons_val]; linarith))
    have h2 := (tendsto_pi_nhds.1 hm 2).eventually (lt_mem_nhds (show 0 < masses b 0 0 2 by
      simp only [masses, Matrix.cons_val]; linarith))
    filter_upwards [h1, h2, hu0] with n h1 h2 h3
    refine ⟨fun x => ?_, hsum _ _⟩
    fin_cases x
    · exact hb.le
    · exact h1.le
    · exact h2.le
    · exact h3
  have hwin : ∀ᶠ n in atTop, Window letters k γ (masses b (u n) (v n)) n := by
    filter_upwards [hm.eventually hN, hpos, eventually_ge_atTop N] with n h1 h2 h3 using h1 h2 n h3
  exact ⟨leading_limit hk hb hb' hu0 hv hw _ ⟨γ, hγ, hwin.mono fun n h => h.1⟩,
    leading_limit hk hb hb' hu0 hv hw _ ⟨γ, hγ, hwin.mono fun n h => h.2⟩⟩

end Limit

end FiniteMath.LawSupport
