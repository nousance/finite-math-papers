module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic

@[expose] public section

/-!
# Strict entropy separation for a nonuniform finite law

These scalar inequalities supply the positive exponential margin used when
sparse relations account for fewer than the requested missing dimensions.
They are independent of the random-matrix dense estimate.
-/

namespace JSS.RateGap
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def collision (w : ι → ℝ) (k : ℕ) : ℝ := ∑ i, w i ^ (k + 1)

def entropy (w : ι → ℝ) : ℝ := -(∑ i, w i * Real.log (w i))

def base (z : ℝ) (w : ι → ℝ) (k : ℕ) : ℝ := max (z ^ k) (collision w k)

theorem collision_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) :
    0 < collision w k :=
  sum_pos (fun i _ => pow_pos (hw i) _) univ_nonempty

theorem base_pos (z : ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) :
    0 < base z w k := (collision_pos hw k).trans_le (le_max_right _ _)

omit [Nonempty ι] in
theorem weighted_power_sum (w : ι → ℝ) (k : ℕ) :
    (∑ i, w i * w i ^ k) = collision w k := by
  simp only [collision, pow_succ, mul_comm]

theorem pow_rpow_ratio {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) (d : ℕ) :
    (x ^ k) ^ ((d : ℝ) / k) = x ^ d := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_div_cancel₀ _ hk0, Real.rpow_natCast]

omit [Nonempty ι] in
/-- Moment interpolation, including the zeroth moment. -/
theorem collision_interpolation {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) {k d : ℕ} (hk : 0 < k) (hdk : d ≤ k) :
    collision w d ≤ (collision w k) ^ ((d : ℝ) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have hj := (Real.concaveOn_rpow
      (show 0 ≤ (d : ℝ) / k by positivity)
      ((div_le_one hk').mpr hd')).le_map_sum
    (t := univ) (w := w) (p := fun i => w i ^ k)
    (fun i _ => (hw i).le) (by simpa using hs)
    (fun i _ => pow_nonneg (hw i).le k)
  simp only [smul_eq_mul] at hj
  simp_rw [pow_rpow_ratio (hw _).le hk] at hj
  rw [weighted_power_sum, weighted_power_sum] at hj
  exact hj

omit [Nonempty ι] in
/-- Strict Jensen for log separates Shannon entropy from each positive
integer collision moment whenever the atom weights are not all equal. -/
theorem entropy_collision_gap {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (hnu : ∃ i j, w i ≠ w j)
    {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (-entropy w) < Real.log (collision w k) := by
  obtain ⟨i, j, hij⟩ := hnu
  have hne : w i ^ k ≠ w j ^ k := by
    intro h
    exact hij ((pow_left_inj₀ (hw i).le (hw j).le hk.ne').mp h)
  have hj := strictConcaveOn_log_Ioi.lt_map_sum
    (t := univ) (w := w) (p := fun i => w i ^ k)
    (fun i _ => hw i) (by simpa using hs)
    (fun i _ => pow_pos (hw i) k) ⟨i, mem_univ _, j, mem_univ _, hne⟩
  simp only [smul_eq_mul] at hj
  rw [weighted_power_sum] at hj
  have he : (∑ i, w i * Real.log (w i ^ k)) = (k : ℝ) * (-entropy w) := by
    simp only [entropy, neg_neg, Real.log_pow, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rwa [he] at hj

omit [Nonempty ι] in
/-- Strict interpolation excludes several independent collision blocks
from equality when the positive weights are nonuniform. -/
theorem collision_strict_interpolation {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (hnu : ∃ i j, w i ≠ w j)
    {k d : ℕ} (hd : 0 < d) (hdk : d < k) :
    collision w d < (collision w k) ^ ((d : ℝ) / k) := by
  have hk : 0 < k := hd.trans hdk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdk' : (d : ℝ) < k := by exact_mod_cast hdk
  obtain ⟨i, j, hij⟩ := hnu
  have hne : w i ^ k ≠ w j ^ k := by
    intro h
    exact hij ((pow_left_inj₀ (hw i).le (hw j).le hk.ne').mp h)
  have hj := (Real.strictConcaveOn_rpow (div_pos hd' hk')
      ((div_lt_one hk').mpr hdk')).lt_map_sum
    (t := univ) (w := w) (p := fun i => w i ^ k)
    (fun i _ => hw i) (by simpa using hs)
    (fun i _ => pow_nonneg (hw i).le k) ⟨i, mem_univ _, j, mem_univ _, hne⟩
  simp only [smul_eq_mul] at hj
  simp_rw [pow_rpow_ratio (hw _).le hk] at hj
  rw [weighted_power_sum, weighted_power_sum] at hj
  exact hj

omit [Nonempty ι] in
/-- Shannon entropy is bounded by the logarithm of the alphabet size. -/
theorem entropy_le_log_card {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) : entropy w ≤ Real.log (Fintype.card ι) := by
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := univ) (w := w) (p := fun i => (w i)⁻¹)
    (fun i _ => (hw i).le) (by simpa using hs) (fun i _ => inv_pos.mpr (hw i))
  have he : (∑ i, w i * Real.log (w i)⁻¹) = entropy w := by
    simp [entropy, Real.log_inv]
  have hinv : (∑ i, w i * (w i)⁻¹) = (Fintype.card ι : ℝ) := by
    simp [(hw _).ne']
  simpa only [smul_eq_mul, he, hinv] using hj

omit [Nonempty ι] in
theorem weight_lt_one [Nontrivial ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (i : ι) : w i < 1 := by
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← hs]
  calc
    w i = ∑ l, if l = i then w l else 0 := by simp
    _ < ∑ l, w l := by
      apply sum_lt_sum
      · intro l _
        split
        · exact le_rfl
        · exact (hw l).le
      · exact ⟨j, mem_univ _, by simp [hj, hw j]⟩

omit [Nonempty ι] in
/-- A positive law on at least two atoms has strictly positive entropy. -/
theorem entropy_pos [Nontrivial ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) : 0 < entropy w := by
  unfold entropy
  rw [← sum_neg_distrib]
  apply sum_pos _ univ_nonempty
  intro i _
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (hw i)
    (Real.log_neg (hw i) (weight_lt_one hw hs i)))

/-- The maximum of the zero-row and collision mechanisms also interpolates. -/
theorem base_interpolation {z : ℝ} (hz : 0 ≤ z) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    {k d : ℕ} (hk : 0 < k) (hdk : d ≤ k) :
    base z w d ≤ (base z w k) ^ ((d : ℝ) / k) := by
  have he : 0 ≤ (d : ℝ) / k := by positivity
  apply max_le
  · rw [← pow_rpow_ratio hz hk d]
    exact Real.rpow_le_rpow (pow_nonneg hz k) (le_max_left _ _) he
  · exact (collision_interpolation hw hs hk hdk).trans
      (Real.rpow_le_rpow (collision_pos hw k).le (le_max_right _ _) he)

theorem base_log_interpolation {z : ℝ} (hz : 0 ≤ z) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    {k d : ℕ} (hk : 0 < k) (hdk : d ≤ k) :
    Real.log (base z w d) ≤ ((d : ℝ) / k) * Real.log (base z w k) := by
  have h := Real.log_le_log (base_pos z hw d) (base_interpolation hz hw hs hk hdk)
  rwa [Real.log_rpow (base_pos z hw k)] at h

/-- A mixture of zero coordinates and a nonempty proper collision block
is strictly below the maximum of the two pure mechanisms, including a tie. -/
theorem mixed_zero_gap {z : ℝ} (hz : 0 ≤ z) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) {k d : ℕ} (hd : 0 < d) (hdk : d < k) :
    z ^ (k - d) * collision w d < base z w k := by
  have hk : 0 < k := hd.trans hdk
  have hb : 0 < base z w k := base_pos z hw k
  rcases eq_or_lt_of_le hz with hz | hz
  · subst z
    simpa [zero_pow (Nat.sub_pos_of_lt hdk).ne'] using hb
  · have hstrict := mul_lt_mul_of_pos_left
      (collision_strict_interpolation hw hs hnu hd hdk) (pow_pos hz (k - d))
    have hzpow : z ^ (k - d) ≤ (base z w k) ^ (((k - d : ℕ) : ℝ) / k) := by
      rw [← pow_rpow_ratio hz.le hk (k - d)]
      exact Real.rpow_le_rpow (pow_nonneg hz.le k) (le_max_left _ _) (by positivity)
    have hcpow : (collision w k) ^ ((d : ℝ) / k) ≤
        (base z w k) ^ ((d : ℝ) / k) :=
      Real.rpow_le_rpow (collision_pos hw k).le (le_max_right _ _) (by positivity)
    have he : (((k - d : ℕ) : ℝ) / k) + ((d : ℝ) / k) = 1 := by
      rw [Nat.cast_sub hdk.le, ← add_div]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
      ring
    calc
      z ^ (k - d) * collision w d < z ^ (k - d) * (collision w k) ^ ((d : ℝ) / k) := hstrict
      _ ≤ (base z w k) ^ (((k - d : ℕ) : ℝ) / k) *
          (base z w k) ^ ((d : ℝ) / k) :=
        mul_le_mul hzpow hcpow (Real.rpow_nonneg (collision_pos hw k).le _)
          (Real.rpow_nonneg hb.le _)
      _ = base z w k := by rw [← Real.rpow_add hb, he, Real.rpow_one]

/-- Every split with fewer than k sparse deficiencies has a strict
exponential gap below the dominant base. No matrix theorem is assumed. -/
theorem residual_log_gap {z : ℝ} (hz : 0 ≤ z) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) {k d : ℕ} (hdk : d < k) :
    Real.log (base z w d) - ((k - d : ℕ) : ℝ) * entropy w <
      Real.log (base z w k) := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le d) hdk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (d : ℝ) < k := by exact_mod_cast hdk
  have hinter := base_log_interpolation hz hw hs hk hdk.le
  have hstrict : (k : ℝ) * (-entropy w) < Real.log (base z w k) :=
    (entropy_collision_gap hw hs hnu hk).trans_le
      (Real.log_le_log (collision_pos hw k) (le_max_right _ _))
  have hdiv : -entropy w < Real.log (base z w k) / k := by
    apply (lt_div_iff₀ hk').mpr
    nlinarith only [hstrict]
  have hmul := mul_lt_mul_of_pos_left hdiv (sub_pos.mpr hd')
  rw [Nat.cast_sub hdk.le]
  have he : (d : ℝ) / k * Real.log (base z w k) +
      ((k : ℝ) - d) * (Real.log (base z w k) / k) = Real.log (base z w k) := by
    field_simp
    ring
  nlinarith only [hinter, hmul, he]

/-- The same strict separation in the probability-base form used in the paper. -/
theorem residual_exp_gap {z : ℝ} (hz : 0 ≤ z) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) {k d : ℕ} (hdk : d < k) :
    base z w d * Real.exp (-((k - d : ℕ) : ℝ) * entropy w) < base z w k := by
  have h := Real.exp_lt_exp.mpr (residual_log_gap hz hw hs hnu hdk)
  simpa only [sub_eq_add_neg, Real.exp_add, Real.exp_log (base_pos z hw d),
    Real.exp_log (base_pos z hw k), neg_mul] using h

/-- A root of the dominant base is strictly above the Shannon base. The
same root satisfies the two one-column hypotheses of the sparse engine. -/
theorem exists_root_entropy_gap {z : ℝ} (hz : 0 ≤ z) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) {k : ℕ} (hk : 0 < k) :
    ∃ β : ℝ, 0 < β ∧ β ^ k = base z w k ∧ z ≤ β ∧
      collision w k ≤ β ^ k ∧ Real.exp (-entropy w) < β := by
  let β := (base z w k) ^ (k : ℝ)⁻¹
  have hM : 0 < base z w k := base_pos z hw k
  have hβ : 0 < β := Real.rpow_pos_of_pos hM _
  have hpow : β ^ k = base z w k := Real.rpow_inv_natCast_pow hM.le hk.ne'
  have hzβ : z ≤ β := (pow_le_pow_iff_left₀ hz hβ.le hk.ne').mp
    (by rw [hpow]; exact le_max_left _ _)
  have hcβ : collision w k ≤ β ^ k := by rw [hpow]; exact le_max_right _ _
  refine ⟨β, hβ, hpow, hzβ, hcβ, ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : (k : ℝ) * (-entropy w) < Real.log (base z w k) :=
    (entropy_collision_gap hw hs hnu hk).trans_le
      (Real.log_le_log (collision_pos hw k) (le_max_right _ _))
  have hdiv : -entropy w < Real.log (base z w k) / k := by
    apply (lt_div_iff₀ hk').mpr
    nlinarith only [hlog]
  rw [← Real.exp_log hβ]
  apply Real.exp_lt_exp.mpr
  change -entropy w < Real.log ((base z w k) ^ (k : ℝ)⁻¹)
  simpa only [Real.log_rpow hM, div_eq_mul_inv, mul_comm] using hdiv

/-- A single positive entropy slack and exponential margin work for every
residual dimension d<k. The finite minimum makes the quantifier order explicit. -/
theorem uniform_residual_log_gap {z : ℝ} (hz : 0 ≤ z) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hnu : ∃ i j, w i ≠ w j) {k : ℕ} (hk : 0 < k) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ d : ℕ, d < k →
      Real.log (base z w d) - ((k - d : ℕ) : ℝ) * (entropy w - ε) ≤
        Real.log (base z w k) - γ := by
  let G : ℕ → ℝ := fun d => Real.log (base z w k) - Real.log (base z w d) +
    ((k - d : ℕ) : ℝ) * entropy w
  have hG (d : ℕ) (hd : d < k) : 0 < G d := by
    have h := residual_log_gap hz hw hs hnu hd
    dsimp [G]
    linarith
  obtain ⟨d₀, hd₀, hmin⟩ := (range k).exists_min_image G ⟨0, mem_range.mpr hk⟩
  have hG₀ := hG d₀ (mem_range.mp hd₀)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨G d₀ / (4 * k), G d₀ / 2, by positivity, by positivity, ?_⟩
  intro d hd
  have hm := hmin d (mem_range.mpr hd)
  have hsub : ((k - d : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k d
  have hprod := mul_le_mul_of_nonneg_right hsub
    (show 0 ≤ G d₀ / (4 * k) by positivity)
  have he : (k : ℝ) * (G d₀ / (4 * k)) = G d₀ / 4 := by
    field_simp
  rw [he] at hprod
  dsimp [G] at hm
  nlinarith only [hm, hprod, hG₀]

end
end JSS.RateGap
