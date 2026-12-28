module

public import Review.ExpansionProof.MarkedStatistic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset Function Core Partition Sixth.Triples
open scoped Classical

/-! # The unmarked signed blocks in the transition polynomial -/

variable {s t : ℕ}

theorem alpha_nonneg (t s : ℕ) : 0 ≤ alpha t s := by
  unfold alpha
  positivity

theorem alpha_eq_zero_of_lt (h : s < t) : alpha t s = 0 := by
  simp [alpha, aCoeff, fullFamily, family_empty h]

theorem alpha_eq_zero_of_gt (h : 2*t < s) : alpha t s = 0 := by
  have he : fullFamily s t = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro W hw
    obtain ⟨hw, ha⟩ := mem_filter.mp hw
    have hu := active_bound hw
    rw [ha, card_fin] at hu
    exact h.not_ge hu
  simp [alpha, aCoeff, he]

theorem alpha_diag (ht : 0 < t) : alpha t t = 0 := by
  have he : family t t = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro W hw
    obtain ⟨k, C, hk, -⟩ := mem_family.mp hw
    have : k = 0 := by omega
    subst k
    exact Fin.elim0 (C.block ⟨0, ht⟩)
  simp [alpha, aCoeff, fullFamily, he]

theorem alpha_top (t : ℕ) : alpha t (2*t) = 1 / (t.factorial : ℝ) := by
  have he : (t.factorial : ℝ) * (aCoeff t (2*t) : ℝ) = (2*t).factorial :=
    by exact_mod_cast aCoeff_top t
  unfold alpha
  field_simp
  linarith

theorem alpha_zero_zero : alpha 0 0 = 1 := by simpa using alpha_top 0

theorem alpha_eq_stat (t s : ℕ) : alpha t s = stat t s unitWeight := by
  by_cases ht : t ≤ s
  · have he : 2 ^ t * raw s (s-t) unitWeight = aCoeff t s * (s-t).factorial := by
      have hp := presentation_count (Nat.sub_add_cancel ht)
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2 : ℕ) ^ (s-t))
      rw [mul_comm (2^t), mul_assoc, ← pow_add, show t + (s-t) = s by omega, mul_assoc _ _ (2^(s-t))]
      simpa [raw, unitWeight] using hp
    have hc : (2 : ℝ)^t * raw s (s-t) unitWeight = (aCoeff t s : ℝ) * (s-t).factorial :=
      by exact_mod_cast he
    rw [alpha, stat, ite_eq_left ht, hc]
    field_simp
  · rw [alpha_eq_zero_of_lt (by omega), stat_eq_zero (by omega)]

theorem alpha_succ (t k : ℕ) :
    (↑(k+1 : ℕ) : ℝ) * alpha t (t+k+1) =
      ∑ a ∈ Icc 1 t, (2 : ℝ)^a / (a+1).factorial * alpha (t-a) (t-a+k) := by
  have hs : t + (k+1) = t+k+1 := by omega
  have he : (↑(k+1 : ℕ) : ℝ) * alpha t (t+k+1) =
      stat t (t+k+1) (mark (fun _ => 1) unitWeight) := by
    rw [alpha_eq_stat, stat_eq hs, stat_eq hs]
    simp only [raw, mark, unitWeight, sum_const, card_fin, smul_eq_mul, mul_one,
      Nat.cast_mul]
    ring
  rw [he, stat_mark_pos (k := k) (t := t) rfl]
  refine sum_congr rfl fun a ha => ?_
  have := (mem_Icc.mp ha).2
  rw [show t+k+1-(a+1) = t-a+k by omega, alpha_eq_stat, Nat.cast_one, mul_one, ordinary]

end FiniteMath.Boundary.Expansion.Marked
end
