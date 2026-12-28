module

public import Review.NearFair.Rectangular
public import Review.Tikhomirov.TheoremA.Params

@[expose] public section

/-! # Dyadic reduction with the lattice cap preserved

Only levels at or above the target `b^n` are counted.  Thus every lattice
scale in the reduction satisfies `N ≤ b^(-n)`; the last dyadic interval
does not introduce an unaccounted factor of two or square root of `n`.
-/

namespace NearFair.Rectangular

open Tikhomirov Tikhomirov.TheoremA Finset

noncomputable section

def BadThreshold (p s L δ ν b : ℝ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Prop :=
  ∃ x ∈ Incomp n δ ν, (shiftMat s A).mulVec x = 0 ∧ b ^ n < threshold p x L

theorem prob_badThreshold_le_of_levels {p s L δ ν b T₀ q : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb : 1 / 2 ≤ b) (hT₀ : T₀ ≤ 1)
    (hq : 0 ≤ q)
    (hthr : ∀ x ∈ Incomp n δ ν, threshold p x L ≤ T₀)
    (hlev : ∀ T : ℝ, b ^ n ≤ T → T ≤ T₀ →
      prob (bernMat p (Fin m) (Fin n)) (LevelEvent p s L δ ν T) ≤ q) :
    prob (bernMat p (Fin m) (Fin n)) (BadThreshold p s L δ ν b) ≤
      ((n : ℝ) + 1) * q := by
  classical
  let J := (range (n + 1)).filter (fun j => b ^ n ≤ T₀ / 2 ^ j)
  have hbottom : T₀ / 2 ^ (n + 1) ≤ b ^ n := by
    calc T₀ / 2 ^ (n + 1) ≤ 1 / 2 ^ (n + 1) :=
        div_le_div_of_nonneg_right hT₀ (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [div_pow, one_pow]
      _ ≤ (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      _ ≤ b ^ n := pow_le_pow_left₀ (by norm_num) hb n
  have hsub : ∀ A : Fin m → Fin n → Bool, BadThreshold p s L δ ν b A →
      ∃ j ∈ J, LevelEvent p s L δ ν (T₀ / 2 ^ j) A := by
    intro A hA
    obtain ⟨x, hx, hk, ht⟩ := hA
    rcases dyadic_cases (hthr x hx) n with h | ⟨j, hj, hlow, hupp⟩
    · exact False.elim (not_lt_of_ge (h.trans hbottom) ht)
    · exact ⟨j, mem_filter.mpr ⟨hj, ht.le.trans hupp⟩, x, hx, hk, hlow, hupp⟩
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hsum := (prob_mono hlaw.nonneg hsub).trans
    (prob_exists_le hlaw.nonneg J (fun j A => LevelEvent p s L δ ν (T₀ / 2 ^ j) A))
  have hbound : ∀ j ∈ J,
      prob (bernMat p (Fin m) (Fin n)) (LevelEvent p s L δ ν (T₀ / 2 ^ j)) ≤ q := by
    intro j hj
    have hlow := (mem_filter.mp hj).2
    have hTnonneg : 0 ≤ T₀ := by
      have hpow : 0 < b ^ n := pow_pos (by linarith) n
      have hpos : 0 < T₀ / 2 ^ j := lt_of_lt_of_le hpow hlow
      have hh := (lt_div_iff₀ (show (0 : ℝ) < 2 ^ j by positivity)).mp hpos
      simpa only [zero_mul] using hh.le
    apply hlev _ hlow
    exact div_le_self hTnonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hcard : J.card ≤ n + 1 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  calc prob (bernMat p (Fin m) (Fin n)) (BadThreshold p s L δ ν b)
      ≤ ∑ j ∈ J, prob (bernMat p (Fin m) (Fin n)) (LevelEvent p s L δ ν (T₀ / 2 ^ j)) := hsum
    _ ≤ ∑ _j ∈ J, q := sum_le_sum hbound
    _ = (J.card : ℝ) * q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * q := by
      apply mul_le_mul_of_nonneg_right _ hq
      exact_mod_cast hcard

end

end NearFair.Rectangular
