module

public import Review.ExpansionProof.ConverseHSWDefs

@[expose] public section

/-! # Half-open threshold levels at the polynomial scale -/

noncomputable section
namespace FiniteMath.Boundary.Converse.HSW

open Finset Tikhomirov _root_.RareZero _root_.RareZero.Projection
open scoped Classical

variable {m n : ℕ} {α ν L T Q : ℝ}

theorem half_pow_le (n : ℕ) : (1/2:ℝ)^n ≤ cutoff n := by
  exact le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))

theorem cutoff_pos (n : ℕ) : 0 < cutoff n :=
  (by positivity : (0:ℝ) < (1/2)^n).trans_le (half_pow_le _)

/-- Every retained scale is in the range of the external covering estimate. -/
theorem scale_cap (hν : 0 ≤ ν) (hν' : ν ≤ 1) (hT : cutoff n ≤ T) :
    ((⌊ν/T⌋₊ - 1 : ℕ) : ℝ) * T ≤ 1 ∧
    ((⌊ν/T⌋₊ - 1 : ℕ) : ℝ) ≤ 2^n / ((n:ℝ)+1)^2 ∧
    ((⌊ν/T⌋₊ - 1 : ℕ) : ℝ) ≤ 2^n := by
  have ht := (cutoff_pos n).trans_le hT
  have hN : ((⌊ν/T⌋₊ - 1 : ℕ):ℝ) ≤ ν/T :=
    (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (Nat.floor_le (div_nonneg hν ht.le))
  have hcap : ((⌊ν/T⌋₊ - 1 : ℕ):ℝ) ≤ 2^n / ((n:ℝ)+1)^2 := by
    calc
      _ ≤ ν/T := hN
      _ ≤ 1/T := div_le_div_of_nonneg_right hν' ht.le
      _ ≤ 1/cutoff n := one_div_le_one_div_of_le (cutoff_pos _) hT
      _ = _ := by
        rw [cutoff, one_div_pow]
        field_simp
  exact ⟨((le_div_iff₀ ht).mp hN).trans hν', hcap, hcap.trans
    (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))))⟩

/-- A strict lower endpoint in every interval is essential here. -/
private theorem dyadic {x R : ℝ} (hx : x ≤ R) (j : ℕ) :
    x ≤ R / 2^(j+1) ∨
      ∃ i ∈ range (j+1), R / 2^i / 2 < x ∧ x ≤ R / 2^i := by
  induction j with
  | zero =>
    by_cases h : x ≤ R / 2^(0+1)
    · exact Or.inl h
    · right
      exact ⟨0, by simp, by simpa using lt_of_not_ge h, by simpa using hx⟩
  | succ j ih =>
    rcases ih with h | ⟨i, hi, hi'⟩
    · by_cases he : x ≤ R / 2^(j+1+1)
      · exact Or.inl he
      · exact Or.inr ⟨j+1, mem_range.mpr (Nat.lt_succ_self _),
          by rw [div_div, ← pow_succ]; exact lt_of_not_ge he, h⟩
    · exact Or.inr ⟨i, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)), hi'⟩

theorem high_bound (V : Target m) (hQ : 0 ≤ Q)
    (htop : ν / Real.sqrt n ≤ 1)
    (hthr : ∀ x ∈ Incomp n α ν, ternaryThreshold 0 x L ≤ ν / Real.sqrt n)
    (hlevel : ∀ T : ℝ, cutoff n ≤ T → T ≤ ν / Real.sqrt n →
      Tikhomirov.prob (ternaryMat 0 m n) (level V α ν L T) ≤ Q) :
    Tikhomirov.prob (ternaryMat 0 m n) (high V α ν L) ≤ ((n:ℝ)+1) * Q := by
  let R := ν / Real.sqrt n
  let J := (range (n+1)).filter (fun i => cutoff n ≤ R / 2^i)
  have hbot : R / 2^(n+1) ≤ cutoff n := by
    calc
      _ ≤ 1 / 2^(n+1) := div_le_div_of_nonneg_right htop (by positivity)
      _ = (1/2:ℝ)^(n+1) := (one_div_pow _ _).symm
      _ ≤ (1/2:ℝ)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
      _ ≤ _ := half_pow_le _
  have hcov (A : Fin m → Fin n → Option Bool) (hA : high V α ν L A) :
      ∃ i ∈ J, level V α ν L (R / 2^i) A := by
    obtain ⟨x, hx, hfit, ht⟩ := hA
    rcases dyadic (hthr x hx) n with h | ⟨i, hi, hlo, hhi⟩
    · exact (ht.not_ge (h.trans hbot)).elim
    · exact ⟨i, mem_filter.mpr ⟨hi, ht.le.trans hhi⟩, x, hx, hfit, hlo, hhi⟩
  have hle (i : ℕ) (hi : i ∈ J) :
      Tikhomirov.prob (ternaryMat 0 m n) (level V α ν L (R / 2^i)) ≤ Q := by
    have hscale := (mem_filter.mp hi).2
    have hR : 0 ≤ R := by
      have hpos := (cutoff_pos _).trans_le hscale
      simpa only [zero_mul] using ((lt_div_iff₀ (show 0 < (2:ℝ)^i by positivity)).mp hpos).le
    exact hlevel _ hscale (div_le_self hR (one_le_pow₀ (by norm_num)))
  have hlaw := isLaw_ternaryMat (ρ := 0) le_rfl zero_le_one m n
  refine (Tikhomirov.prob_mono hlaw.nonneg hcov).trans ?_
  refine (Tikhomirov.prob_exists_le hlaw.nonneg J
    (fun i => level V α ν L (R / 2^i))).trans ?_
  refine (sum_le_sum hle).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hQ
  exact_mod_cast (card_le_card (filter_subset _ (range (n+1)))).trans_eq (card_range _)

end FiniteMath.Boundary.Converse.HSW
end
