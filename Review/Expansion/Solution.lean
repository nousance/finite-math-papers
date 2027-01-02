module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecificLimits.Normed
public import Review.NearFair.General.FairPolynomials
public import Review.NearFair.ThirdAllDimensions
public import Review.NearFair.Profiles.LeadingProbability

@[expose] public section

/-!
# Three terms of the fixed-corank expansion for random sign matrices

The event is counted over all binary arrays. Each array represents one
real sign matrix. Every array has probability 2^(-n²). All cutoff and
error constants may depend on the fixed corank.
-/

noncomputable section
namespace FiniteMath.Review.Expansion

open Filter Topology
open scoped Classical

def signs {n : ℕ} (W : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if W i j then 1 else -1

def tail (n k : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun W => (signs W).rank + k ≤ n)).card : ℝ) / (2 : ℝ) ^ (n * n)

def point (n k : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun W => (signs W).rank + k = n)).card : ℝ) / (2 : ℝ) ^ (n * n)

/-- Partitions of n labels into n−d blocks, zero if d > n. -/
def partitions (n d : ℕ) : ℕ :=
  if d ≤ n then Nat.stirlingSecond n (n - d) else 0

def expansion (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) * partitions n k * (1 / 2 : ℝ) ^ (k * n) +
  (2 : ℝ) ^ (k + 3) * partitions n (k - 1) *
    (n - (k - 1)).choose 4 * ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n +
  ((2 : ℝ) ^ (k + 5) * partitions n (k - 1) * (n - (k - 1)).choose 6 +
    15 * (2 : ℝ) ^ (k + 4) * partitions n (k - 2) * (n - (k - 2)).choose 6) *
      ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n

def expansionTwo (n : ℕ) : ℝ :=
  (24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * ((1 : ℝ) / 4) ^ n +
    (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * ((3 : ℝ) / 16) ^ n +
    (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) *
      ((5 : ℝ) / 32) ^ n

def bitTail (n k : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun W => (show Matrix (Fin n) (Fin n) ℝ from
      fun i j => if W i j then 1 else 0).rank + k ≤ n)).card : ℝ) / (2 : ℝ) ^ (n * n)

open _root_.NearFair _root_.NearFair.General Tikhomirov

/-- Eliminate the associated Stirling count in favor of Mathlib's ordinary one. -/
theorem partitions_eq (n d : ℕ) : partitions n d = extendedMainCount d n := by
  apply eq_extendedMainCount_of_recurrence partitions
  · intro m
    simp [partitions, Nat.stirlingSecond_self]
  · intro k
    simp [partitions]
  · intro m k
    rcases lt_trichotomy m k with h | h | h
    · simp [partitions, show ¬ k + 1 ≤ m + 1 by omega,
        show ¬ k + 1 ≤ m by omega, show ¬ k ≤ m by omega]
    · subst m
      simp [partitions]
    · have h₁ : m - k = m - (k + 1) + 1 := by omega
      have h₂ : m + 1 - (k + 1) = m - k := by omega
      simp only [partitions, ite_eq_left (show k + 1 ≤ m + 1 by omega),
        ite_eq_left (show k + 1 ≤ m by omega), ite_eq_left (show k ≤ m by omega), h₂]
      rw [h₁, Nat.stirlingSecond_succ_succ, add_comm]

theorem expansion_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    expansion n k = fairLeadingPolynomial n k + fairSecondPolynomial n k +
      fairThirdPolynomial n k := by
  simp only [expansion, fairLeadingPolynomial, fairSecondPolynomial,
    fairThirdPolynomial, partitions_eq,
    extendedMainCount_eq_mainCount (show 0 < k by omega),
    extendedMainCount_eq_mainCount (show 0 < k - 1 by omega)]

theorem tail_eq (n k : ℕ) : tail n k = R (1 / 2) k n := by
  unfold R
  rw [prob_bernMat_half_eq_count]
  unfold tail
  congr 3
  ext W
  simp only [Finset.mem_filter, UnrestrictedRankDefect]
  rfl

theorem point_add_tail (n k : ℕ) : point n k + tail n (k + 1) = tail n k := by
  let E := fun W : Fin n → Fin n → Bool => (signs W).rank + k = n
  let T := fun W : Fin n → Fin n → Bool => (signs W).rank + (k + 1) ≤ n
  let U := fun W : Fin n → Fin n → Bool => (signs W).rank + k ≤ n
  have h : (Finset.univ.filter E) ∪ (Finset.univ.filter T) = Finset.univ.filter U := by
    ext W
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E, T, U]
    omega
  have hd : Disjoint (Finset.univ.filter E) (Finset.univ.filter T) := by
    rw [Finset.disjoint_left]
    intro W he ht
    simp only [Finset.mem_filter, E, T] at he ht
    omega
  change ((Finset.univ.filter E).card : ℝ) / _ + ((Finset.univ.filter T).card : ℝ) / _ =
    ((Finset.univ.filter U).card : ℝ) / _
  rw [← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint hd, h]

theorem next_tail_bound {k : ℕ} (hk : 2 ≤ k) {b : ℝ}
    (hb : (1 / 2 : ℝ) ^ (k + 1) < b) (hb₁ : b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, tail n (k + 1) ≤ C * b ^ n := by
  have hr := upperRate_R_all_k (show 2 ≤ k + 1 by omega) b hb
  have hb₀ : 0 < b := lt_trans (by positivity) hb
  obtain ⟨w, C, hw, _, hC, H⟩ := all_dimensions_of_uniformExp hb₀ hb₁ (fun _ => 1)
    (fun n p hp hq => (isLaw_bernMat hp hq (Fin n) (Fin n)).prob_le_one _) hr
  refine ⟨C, hC, fun n => ?_⟩
  rw [tail_eq]
  exact H n (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)

theorem point_bound {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : (1 / 2 : ℝ) ^ (k + 1) < b)
    (hb₁ : b ≤ 1) (F : ℕ → ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |tail n k - F n| ≤ C * b ^ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |point n k - F n| ≤ C * b ^ n := by
  obtain ⟨C, hC, H⟩ := h
  obtain ⟨D, hD, J⟩ := next_tail_bound hk hb hb₁
  refine ⟨C + D, add_pos hC hD, fun n => ?_⟩
  have h₀ : 0 ≤ tail n (k + 1) := by
    rw [tail_eq]
    exact R_nonneg (by norm_num) (by norm_num) _ _
  have h₁ := point_add_tail n k
  have h₂ := abs_le.mp (H n)
  rw [add_mul, abs_le]
  constructor <;> linarith [J n]

/-- The first three terms for the corank tail, with a strict exponential gap. -/
theorem three_terms (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail n k - expansion n k| ≤ C * ((121 / 200 : ℝ) * (1 / 2) ^ k) ^ n := by
  have hu := uniformExp_of_strictRate (strictRate_third_error_all hk)
  have hb : (121 / 200 : ℝ) * (1 / 2) ^ k ≤ 1 := by
    have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)
    linarith
  obtain ⟨w, C, hw, _, hC, H⟩ := all_dimensions_of_uniformExp (by positivity) hb
    (fun n => 1 + 2 * (Fintype.card (HigherThirdLabel n k) : ℝ))
    (fun n p hp hq => higherThird_error_finite hp hq n k) hu
  refine ⟨C, hC, fun n => ?_⟩
  have h := H n (1 / 2) (by simpa only [sub_self, abs_zero] using hw.le)
  rw [leadingMoment_eq_fairPolynomial hk, secondMoment_eq_fairPolynomial hk,
    thirdMoment_eq_fairPolynomial hk] at h
  rw [tail_eq, expansion_eq hk]
  exact h

/-- Exact corank has the same three terms. -/
theorem three_terms_exact (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |point n k - expansion n k| ≤ C * ((121 / 200 : ℝ) * (1 / 2) ^ k) ^ n := by
  apply point_bound hk _ _ (fun n => expansion n k) (three_terms k hk)
  · rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  · have h : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-- Explicit coefficients at corank two with an improved remainder. -/
theorem corank_two :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail n 2 - expansionTwo n| ≤ C * ((29 : ℝ) / 200) ^ n := by
  obtain ⟨C, hC, H⟩ := _root_.NearFair.theoremT_fair
  refine ⟨C, hC, fun n => ?_⟩
  rw [tail_eq]
  exact H n

/-- The improved error bound also holds at exact corank two. -/
theorem corank_two_exact :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |point n 2 - expansionTwo n| ≤ C * ((29 : ℝ) / 200) ^ n := by
  exact point_bound (k := 2) (by decide) (by norm_num) (by norm_num) expansionTwo corank_two

/-- In particular, the leading probability is (2/k!) n^(2k) 2^(-kn). -/
theorem leading_constant (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => tail n k /
      ((n : ℝ) ^ (2 * k) * ((1 / 2 : ℝ) ^ k) ^ n))
      atTop (𝓝 (2 / (k.factorial : ℝ))) := by
  simp only [tail_eq, R_eq_corank_probability]
  exact _root_.NearFair.Profiles.leading_fair_crossover hk

/-- The same leading constant holds for the exact probability. -/
theorem leading_constant_exact (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => point n k /
      ((n : ℝ) ^ (2 * k) * ((1 / 2 : ℝ) ^ k) ^ n))
      atTop (𝓝 (2 / (k.factorial : ℝ))) := by
  have h := (leading_constant k hk).sub
    ((leading_constant (k+1) (by omega)).mul
      (tendsto_pow_const_mul_const_pow_of_lt_one 2
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)))
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← point_add_tail n k, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add,
    pow_succ (1 / 2 : ℝ) k, mul_pow]
  field_simp
  ring

/-- Border reduction transfers all three terms to independent fair bits over ℝ. -/
theorem bit_three_terms (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |bitTail n k - expansion (n + 1) k| ≤
        C * ((121 / 200 : ℝ) * (1 / 2) ^ k) ^ (n + 1) := by
  obtain ⟨C, hC, H⟩ := three_terms k hk
  refine ⟨C, hC, fun n => ?_⟩
  have he : bitTail n k = tail (n + 1) k := by
    rw [tail_eq]
    change bitTail n k = prob (bernMat (1 / 2) (Fin (n+1)) (Fin (n+1)))
      (fun W => (signMatrixRect W).rank + k ≤ n + 1)
    rw [← fair_bit_probability_eq_sign_succ, prob_bernMat_half_eq_count]
    unfold bitTail
    congr 3
    ext W
    simp only [Finset.mem_filter]
    rfl
  rw [he]
  exact H (n + 1)

#print axioms three_terms
#print axioms three_terms_exact
#print axioms corank_two
#print axioms corank_two_exact
#print axioms leading_constant
#print axioms leading_constant_exact
#print axioms bit_three_terms

end FiniteMath.Review.Expansion
end
