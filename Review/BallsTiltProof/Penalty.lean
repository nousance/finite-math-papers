module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! The penalty for many disjoint high scores changes little with one column. -/

noncomputable section
namespace BallsRows
open Finset
open scoped Classical

/-- The number z cut to the interval from 0 to 1. -/
def clip (z : ℝ) : ℝ := min 1 (max 0 z)
def excess (R a v : ℝ) : ℝ := clip ((v - a) / R) ^ 2

lemma clip_nonneg (z : ℝ) : 0 ≤ clip z := le_min zero_le_one (le_max_left _ _)
lemma clip_le (z : ℝ) : clip z ≤ 1 := min_le_left _ _
lemma clip_mono {y z : ℝ} (h : y ≤ z) : clip y ≤ clip z := min_le_min_left _ (max_le_max_left _ h)
lemma clip_lip {y z q : ℝ} (hq : 0 ≤ q) (h : z ≤ y + q) : clip z ≤ clip y + q := by
  unfold clip
  rcases le_total z 0 with h1 | h1
  · rw [max_eq_left h1, min_eq_right zero_le_one]
    have := clip_nonneg y; unfold clip at this; linarith
  · rw [max_eq_right h1]
    rcases le_total 1 y with h2 | h2
    · rw [max_eq_right (by linarith), min_eq_left h2]; have := min_le_left 1 z; linarith
    · have h3 : max 0 y ≤ 1 := max_le zero_le_one h2
      rw [min_eq_right h3]
      have := min_le_right 1 z; have := le_max_right 0 y; linarith

variable {n h : ℕ}

/-- The collections of disjoint sets of h lines. -/
def families (n h : ℕ) : Finset (Finset (Finset (Fin n))) :=
  {P | (∀ I ∈ P, #I = h) ∧ ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J}

lemma families_nonempty : (families n h).Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩

/-- The penalty min(10 Λ, w max over disjoint collections of the sum of the excesses). -/
def penalty (h : ℕ) (Λ w R a : ℝ) (S : Finset (Fin n) → ℝ) : ℝ :=
  min (10 * Λ) (w * (families n h).sup' families_nonempty fun P => ∑ I ∈ P, excess R a (S I))

lemma penalty_ge {Λ w R a : ℝ} (hw : 0 ≤ w) {S : Finset (Fin n) → ℝ} {P : Finset (Finset (Fin n))} (hP : P ∈ families n h) :
    min (10 * Λ) (w * ∑ I ∈ P, excess R a (S I)) ≤ penalty h Λ w R a S := by
  unfold penalty
  gcongr
  exact le_sup' (fun P => ∑ I ∈ P, excess R a (S I)) hP

theorem penalty_changes {Λ w R a B : ℝ} (hΛ : 0 ≤ Λ) (hw : 0 ≤ w) (hR : 0 < R) (hB : 0 ≤ B) {S : Finset (Fin n) → ℝ} {S' : Fin n → Finset (Fin n) → ℝ}
    (near : ∀ j I, #I = h → |S I - S' j I| ≤ B) (same : ∀ j I, j ∉ I → S' j I = S I)
    (less : ∀ j, penalty h Λ w R a (S' j) ≤ penalty h Λ w R a S) :
    ∑ j, (penalty h Λ w R a S - penalty h Λ w R a (S' j)) ^ 2 ≤ 4 * h * w * (B / R) ^ 2 * (10 * Λ + 2 * w * (B / R)) := by
  obtain ⟨P, hP, eP⟩ := exists_mem_eq_sup' (s := families n h) families_nonempty (fun P => ∑ I ∈ P, excess R a (S I))
  have hP' := (mem_filter.1 hP).2
  obtain ⟨q, hq⟩ : ∃ q, q = B / R := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨x, hx⟩ : ∃ x : Finset (Fin n) → ℝ, x = fun I => clip ((S I - a) / R) := ⟨_, rfl⟩
  have x0 : ∀ I, 0 ≤ x I := fun I => by rw [hx]; exact clip_nonneg _
  have x1 : ∀ I, x I ≤ 1 := fun I => by rw [hx]; exact clip_le _
  have eS : ∀ I, excess R a (S I) = x I ^ 2 := fun I => by rw [hx]; rfl
  have pen : penalty h Λ w R a S = min (10 * Λ) (w * ∑ I ∈ P, x I ^ 2) := by
    unfold penalty; rw [eP]; simp only [eS]
  -- one column
  have few : ∀ j, #{I ∈ P | j ∈ I} ≤ 1 := by
    intro j
    refine card_le_one.2 fun I hI J hJ => ?_
    by_contra hne
    exact disjoint_left.1 (hP'.2 I (mem_filter.1 hI).1 J (mem_filter.1 hJ).1 hne) (mem_filter.1 hI).2 (mem_filter.1 hJ).2
  have low : ∀ j, w * ∑ I ∈ P, x I ^ 2 ≤ w * ∑ I ∈ P, excess R a (S' j I) + 2 * w * q * ∑ I ∈ P with j ∈ I, x I := by
    intro j
    have : ∀ I ∈ P, x I ^ 2 - excess R a (S' j I) ≤ 2 * q * if j ∈ I then x I else 0 := by
      intro I hI
      by_cases hj : j ∈ I
      · rw [ite_eq_left hj]
        have h1 := (abs_le.1 (near j I (hP'.1 I hI))).2
        have h2 : x I ≤ clip ((S' j I - a) / R) + q := by
          rw [hx]
          refine clip_lip q0 ?_
          rw [hq, ← add_div]
          gcongr; linarith
        have h3 := clip_nonneg ((S' j I - a) / R)
        unfold excess
        by_cases h4 : x I ≤ clip ((S' j I - a) / R)
        · have : x I ^ 2 ≤ clip ((S' j I - a) / R) ^ 2 := pow_le_pow_left₀ (x0 I) h4 2
          have := mul_nonneg q0 (x0 I); linarith
        · push Not at h4
          have := x0 I
          nlinarith
      · rw [ite_eq_right hj, same j I hj, eS]; simp
    have := sum_le_sum this
    rw [sum_sub_distrib, ← mul_sum, ← sum_filter] at this
    have := mul_le_mul_of_nonneg_left this hw
    linarith
  have sq : ∀ j, (∑ I ∈ P with j ∈ I, x I) ^ 2 = ∑ I ∈ P with j ∈ I, x I ^ 2 := by
    intro j
    rcases card_le_one_iff_subset_singleton.1 (few j) with ⟨I, hI⟩
    rcases subset_singleton_iff.1 hI with h1 | h1 <;> rw [h1] <;> simp
  have le1 : ∀ j, ∑ I ∈ P with j ∈ I, x I ≤ 1 := by
    intro j
    calc _ ≤ ∑ I ∈ P with j ∈ I, (1 : ℝ) := sum_le_sum fun I _ => x1 I
      _ = #{I ∈ P | j ∈ I} := by simp
      _ ≤ 1 := by exact_mod_cast few j
  have s0 : ∀ j, 0 ≤ ∑ I ∈ P with j ∈ I, x I := fun j => sum_nonneg fun I _ => x0 I
  have dle : ∀ j, penalty h Λ w R a S - penalty h Λ w R a (S' j) ≤ 2 * w * q * ∑ I ∈ P with j ∈ I, x I := by
    intro j
    have h1 := penalty_ge (Λ := Λ) (R := R) (a := a) hw (S := S' j) hP
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hw) q0) (s0 j)
    rw [pen]
    have h3 : min (10 * Λ) (w * ∑ I ∈ P, x I ^ 2) ≤ min (10 * Λ) (w * ∑ I ∈ P, excess R a (S' j I)) + 2 * w * q * ∑ I ∈ P with j ∈ I, x I := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith) (low j)
    linarith
  rw [← hq]
  have rhs : 0 ≤ 10 * Λ + 2 * w * q := by positivity
  by_cases all : ∀ j, penalty h Λ w R a (S' j) = penalty h Λ w R a S
  · rw [sum_eq_zero fun j _ => by rw [all j]; simp]; positivity
  · push Not at all
    obtain ⟨j₀, hj₀⟩ := all
    have lt := lt_of_le_of_ne (less j₀) hj₀
    have top : w * ∑ I ∈ P, x I ^ 2 ≤ 10 * Λ + 2 * w * q := by
      have h1 := penalty_ge (Λ := Λ) (R := R) (a := a) hw (S := S' j₀) hP
      have h2 : penalty h Λ w R a S ≤ 10 * Λ := min_le_left _ _
      have h3 : w * ∑ I ∈ P, excess R a (S' j₀ I) < 10 * Λ := by
        by_contra h4; push Not at h4
        rw [min_eq_left h4] at h1; linarith
      have h5 := mul_le_mul_of_nonneg_left (le1 j₀) (mul_nonneg (mul_nonneg zero_le_two hw) q0)
      have := low j₀; linarith
    calc _ ≤ ∑ j, (2 * w * q) ^ 2 * ∑ I ∈ P with j ∈ I, x I ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          rw [← sq, ← mul_pow]
          exact pow_le_pow_left₀ (by linarith [less j]) (dle j) 2
      _ = (2 * w * q) ^ 2 * ∑ I ∈ P, #I * x I ^ 2 := by
          rw [← mul_sum]; congr 1
          simp only [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun I _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]; simp
      _ = (4 * h * w * q ^ 2) * (w * ∑ I ∈ P, x I ^ 2) := by
          rw [sum_congr rfl fun I hI => by rw [hP'.1 I hI], ← mul_sum]; ring
      _ ≤ _ := by gcongr

end BallsRows
