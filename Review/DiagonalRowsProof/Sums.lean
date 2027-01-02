module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Sums over the triples of residual rows -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset

lemma pairs {κ : Type} (R : Finset κ) (f : κ → ℝ) :
    ∑ i ∈ R, ∑ j ∈ R, (f i - f j) ^ 2 = 2 * #R * ∑ i ∈ R, f i ^ 2 - 2 * (∑ i ∈ R, f i) ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_assoc, ← mul_sum]
  rw [← sum_mul]; ring

variable {κ : Type} [DecidableEq κ] {n : ℕ}

/-- Without the two terms at i and j. -/
lemma leave (R : Finset κ) {i j : κ} (hi : i ∈ R) (hj : j ∈ R) (f : κ → ℝ) (hf : i = j → ∀ k, f k = 0) :
    ∑ k ∈ R with k ≠ i ∧ k ≠ j, f k = ∑ k ∈ R, f k - f i - f j := by
  by_cases e : i = j
  · simp [hf e]
  · have : R.filter (fun k => k ≠ i ∧ k ≠ j) = (R.erase i).erase j := by ext k; simp; tauto
    rw [this]
    have h1 := add_sum_erase R f hi
    have h2 := add_sum_erase (R.erase i) f (mem_erase.2 ⟨Ne.symm e, hj⟩)
    linarith

/-- The inner products. -/
def gr (x : κ → Fin n → ℝ) (i j : κ) : ℝ := ∑ l, x i l * x j l

theorem triple_sum (x : κ → Fin n → ℝ) (R : Finset κ) {s c N : ℝ} (hs : ∀ k l, x k l ^ 2 = s + c * x k l)
    (hN : ∀ k ∈ R, gr x k k = N) (hd : ∀ i j l, (x i l - x j l) ^ 2 * (x i l ^ 2 + x j l ^ 2) = (x i l - x j l) ^ 2 * (1 - 2 * s)) :
    ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R with k ≠ i ∧ k ≠ j, ((gr x i k - gr x j k) ^ 2 - ∑ l, (x i l - x j l) ^ 2 * x k l ^ 2) =
      2 * (#R - 1) * ∑ i ∈ R, ∑ k ∈ R, gr x i k ^ 2 - 2 * ∑ k ∈ R, (∑ i ∈ R, gr x i k) ^ 2 - 2 * #R ^ 2 * N ^ 2 +
        4 * N * ∑ l, (∑ k ∈ R, x k l) ^ 2 -
        ∑ l, (#R * s + c * ∑ k ∈ R, x k l - (1 - 2 * s)) * (2 * #R * (#R * s + c * ∑ k ∈ R, x k l) - 2 * (∑ k ∈ R, x k l) ^ 2) := by
  have col : ∀ l, ∑ k ∈ R, x k l ^ 2 = #R * s + c * ∑ k ∈ R, x k l := by
    intro l; simp only [hs]; rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
  have step : ∀ i ∈ R, ∀ j ∈ R, ∑ k ∈ R with k ≠ i ∧ k ≠ j, ((gr x i k - gr x j k) ^ 2 - ∑ l, (x i l - x j l) ^ 2 * x k l ^ 2) =
      ∑ k ∈ R, (gr x i k - gr x j k) ^ 2 - ∑ l, (x i l - x j l) ^ 2 * ∑ k ∈ R, x k l ^ 2 - 2 * (N - gr x i j) ^ 2 +
        ∑ l, (x i l - x j l) ^ 2 * (1 - 2 * s) := by
    intro i hi j hj
    rw [leave R hi hj]
    · have sym : gr x j i = gr x i j := sum_congr rfl fun _ _ => mul_comm _ _
      have D : ∑ l, (x i l - x j l) ^ 2 * (1 - 2 * s) = ∑ l, (x i l - x j l) ^ 2 * x i l ^ 2 + ∑ l, (x i l - x j l) ^ 2 * x j l ^ 2 := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by rw [← hd]; ring
      have E : ∑ k ∈ R, ∑ l, (x i l - x j l) ^ 2 * x k l ^ 2 = ∑ l, (x i l - x j l) ^ 2 * ∑ k ∈ R, x k l ^ 2 := by
        rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [mul_sum]
      rw [sum_sub_distrib, E, D, hN i hi, hN j hj, sym]; ring
    · rintro rfl k; simp
  rw [sum_congr rfl fun i hi => sum_congr rfl (step i hi)]
  simp only [sum_add_distrib, sum_sub_distrib]
  have A : ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R, (gr x i k - gr x j k) ^ 2 =
      2 * #R * ∑ i ∈ R, ∑ k ∈ R, gr x i k ^ 2 - 2 * ∑ k ∈ R, (∑ i ∈ R, gr x i k) ^ 2 := by
    have : ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R, (gr x i k - gr x j k) ^ 2 = ∑ k ∈ R, ∑ i ∈ R, ∑ j ∈ R, (gr x i k - gr x j k) ^ 2 := by
      rw [sum_comm' (t' := R) (s' := fun _ => R) (by simp)]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
    rw [this, sum_congr rfl fun k _ => pairs R fun i => gr x i k, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm]
  have B : ∀ g : Fin n → ℝ, ∑ i ∈ R, ∑ j ∈ R, ∑ l, (x i l - x j l) ^ 2 * g l =
      ∑ l, (2 * #R * (#R * s + c * ∑ k ∈ R, x k l) - 2 * (∑ k ∈ R, x k l) ^ 2) * g l := by
    intro g
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← col, ← pairs R fun i => x i l, sum_mul]
    exact sum_congr rfl fun i _ => by rw [sum_mul]
  have E : ∑ i ∈ R, ∑ j ∈ R, 2 * (N - gr x i j) ^ 2 =
      2 * #R ^ 2 * N ^ 2 - 4 * N * ∑ l, (∑ k ∈ R, x k l) ^ 2 + 2 * ∑ i ∈ R, ∑ k ∈ R, gr x i k ^ 2 := by
    have e : ∑ i ∈ R, ∑ j ∈ R, gr x i j = ∑ l, (∑ k ∈ R, x k l) ^ 2 := by
      unfold gr
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      exact sum_congr rfl fun l _ => by rw [sq, sum_mul_sum]
    have : ∀ i j, 2 * (N - gr x i j) ^ 2 = 2 * N ^ 2 - 4 * N * gr x i j + 2 * gr x i j ^ 2 := fun i j => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, e, sum_const, nsmul_eq_mul]
    ring
  rw [A, B, B, E]
  simp only [col]
  have F : ∑ l, (#R * s + c * ∑ k ∈ R, x k l - (1 - 2 * s)) * (2 * #R * (#R * s + c * ∑ k ∈ R, x k l) - 2 * (∑ k ∈ R, x k l) ^ 2) =
      ∑ l, (2 * #R * (#R * s + c * ∑ k ∈ R, x k l) - 2 * (∑ k ∈ R, x k l) ^ 2) * (#R * s + c * ∑ k ∈ R, x k l) -
        ∑ l, (2 * #R * (#R * s + c * ∑ k ∈ R, x k l) - 2 * (∑ k ∈ R, x k l) ^ 2) * (1 - 2 * s) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
  rw [F]; ring

/-- The diagonal part is nearly deterministic. -/
theorem diagonal_part {M s c h : ℝ} (hM : 1 ≤ M) (h0 : 0 ≤ h) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 4) (hc : |c| ≤ 1) (r : Fin n → ℝ)
    (r0 : ∑ l, r l = 0) (hr : ∀ l, |r l| ≤ h) :
    |∑ l, (M * s + c * r l - (1 - 2 * s)) * (2 * M * (M * s + c * r l) - 2 * r l ^ 2) - n * (2 * M ^ 2 * s * (M * s - (1 - 2 * s)))| ≤
      8 * (h + 1) ^ 3 * M * n := by
  have e : ∑ l, (M * s + c * r l - (1 - 2 * s)) * (2 * M * (M * s + c * r l) - 2 * r l ^ 2) - n * (2 * M ^ 2 * s * (M * s - (1 - 2 * s))) =
      ∑ l, (-2 * (M * s - (1 - 2 * s)) * r l ^ 2 + 2 * M * c ^ 2 * r l ^ 2 - 2 * c * r l ^ 3) := by
    have : ∀ l, (M * s + c * r l - (1 - 2 * s)) * (2 * M * (M * s + c * r l) - 2 * r l ^ 2) =
        2 * M ^ 2 * s * (M * s - (1 - 2 * s)) + (2 * M * c * (M * s - (1 - 2 * s)) + 2 * M ^ 2 * s * c) * r l +
          (-2 * (M * s - (1 - 2 * s)) * r l ^ 2 + 2 * M * c ^ 2 * r l ^ 2 - 2 * c * r l ^ 3) := fun l => by ring
    simp only [this]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum (a := 2 * M * c * (M * s - (1 - 2 * s)) + 2 * M ^ 2 * s * c), r0]; simp
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (8 * (h + 1) ^ 3 * M) fun l _ => ?_).trans (le_of_eq (by simp; ring)))
  have a1 : r l ^ 2 ≤ h ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr l) 2
  have a2 : |r l| ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hr l) 3
  have a3 : |M * s - (1 - 2 * s)| ≤ M := by rw [abs_le]; constructor <;> nlinarith
  have a4 : c ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc
  have b1 : |-2 * (M * s - (1 - 2 * s)) * r l ^ 2| ≤ 2 * M * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (r l))]
    norm_num
    gcongr
  have b2 : |2 * M * c ^ 2 * r l ^ 2| ≤ 2 * M * 1 * h ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; gcongr
  have b3 : |2 * c * r l ^ 3| ≤ 2 * 1 * h ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow]
    rw [abs_two]
    gcongr
  have t := (abs_sub _ _).trans (add_le_add_left (abs_add_le (-2 * (M * s - (1 - 2 * s)) * r l ^ 2) (2 * M * c ^ 2 * r l ^ 2)) |2 * c * r l ^ 3|)
  refine t.trans ?_
  have : h ^ 3 ≤ M * h ^ 3 := le_mul_of_one_le_left (by positivity) hM
  have M0 : 0 ≤ M := by linarith
  nlinarith [mul_nonneg M0 h0, mul_nonneg M0 (sq_nonneg h), mul_nonneg M0 (pow_nonneg h0 3)]

end DiagonalRows
