module

public import Review.MarginPolyProof.Counts
public import Review.MarginMatchProof.Facts

@[expose] public section

/-! # Polynomial bounds for singularity in regular squares

The lower bound for exact deficiency one and the upper bound on one row
link use only dense enumeration. The upper bound for all causes also uses
the dyadic moment hypothesis. -/

noncomputable section
namespace MarginPoly
open MarginLowRank.Answer MarginMatch MarginPairs
open scoped Classical

lemma expected_upper {n : ℕ} (hn : 0 < n) (d : ℕ) (p : ℝ) :
    expected 1 n n d p ≤ 2 * (n : ℝ) ^ 2 / n.choose d := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have bound : lam p n n ≤ 4 := by
    unfold lam
    rw [div_self n0.ne']
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    split_ifs <;> linarith [Real.exp_one_lt_d9]
  have card : (n.descFactorial (2 * 1) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.descFactorial_le_pow n 2
  unfold expected
  rw [pow_one, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, mul_one]
  calc _ ≤ (n : ℝ) ^ 2 / (2 * n.choose d) * 4 := by
          apply mul_le_mul _ bound _ (by positivity)
          · exact div_le_div_of_nonneg_right card (by positivity)
          · unfold lam
            split_ifs <;> positivity
    _ = _ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

/-- Row links give a lower bound for exact deficiency one and an upper
bound on the contribution of the row-link event. -/
theorem links (cgm : DenseEnumeration) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      c * (n : ℝ) ^ 2 / n.choose d ≤ pr n n d d (fun X => deficiency X = 1) ∧
      pr n n d d (MarginGain.Answer.LinkForest p 1) ≤ 4 * (n : ℝ) ^ 2 / n.choose d := by
  obtain ⟨κ, hκ, low⟩ := expected_low 1 one_pos
  obtain ⟨N, facts'⟩ := facts cgm (le_refl 1) one_pos hη hη1 (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨κ / 2, by positivity, N, fun n d hn p p1 p2 hd => ?_⟩
  have one : 1 * (n : ℝ) ≤ n := (one_mul _).le
  obtain ⟨room, pose, lo, up, tail, extra, -⟩ := facts' n n hn one le_rfl p p1 p2 d d hd hd
  have dn := degree_le (by linarith : p ≤ 1) hd
  have n0 : 0 < n := by omega
  constructor
  · have split : pr n n d d (Matching p 1) ≤ pr n n d d (fun X => deficiency X = 1) +
        pr n n d d (fun X => 1 + 1 ≤ deficiency X) := by
      apply pr_or
      intro X reg m
      have := matching_deficit reg hd (by omega : 2 * 1 + 2 ≤ n) m
      omega
    have h := low n n d p n0 dn (by omega) one
    rw [pow_one, mul_one] at h
    rw [show κ / 2 * (n : ℝ) ^ 2 / n.choose d = (κ * (n : ℝ) ^ 2 / n.choose d) / 2 by ring]
    linarith
  · have split : pr n n d d (MarginGain.Answer.LinkForest p 1) ≤
        pr n n d d (Matching p 1) + pr n n d d
          (fun X => MarginGain.Answer.LinkForest p 1 X ∧ ¬ Matching p 1 X) :=
      pr_or fun X _ h => or_iff_not_imp_left.2 fun h' => ⟨h, h'⟩
    have h := expected_upper n0 d p
    rw [show 4 * (n : ℝ) ^ 2 / n.choose d = 2 * (2 * (n : ℝ) ^ 2 / n.choose d) by ring]
    linarith

/-- Polynomial bounds for the exact and tail events, uniform in the dense range. -/
theorem poly_rate (cgm : DenseEnumeration) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (mom : DyadicMoments η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      (d : ℝ) = p * n →
        c * (n : ℝ) ^ 2 / n.choose d ≤ pr n n d d (fun X => deficiency X = 1) ∧
        pr n n d d (fun X => deficiency X = 1) ≤ pr n n d d (fun X => 1 ≤ deficiency X) ∧
        pr n n d d (fun X => 1 ≤ deficiency X) ≤ C * (n : ℝ) ^ 16 / n.choose d := by
  obtain ⟨c, hc, N₁, pairs⟩ := links cgm hη hη1
  obtain ⟨C, hC, N₂, rest⟩ := outside_links hη hη1 mom
  refine ⟨c, 4 + C, hc, by positivity, max N₁ (max N₂ 1), fun n d hn p p1 p2 hd => ?_⟩
  obtain ⟨lo, up⟩ := pairs n d (by omega) p p1 p2 hd
  have rem := rest n d (by omega) p p1 p2 hd
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨lo, pr_mono fun X _ h => h.ge, ?_⟩
  have split : pr n n d d (fun X => 1 ≤ deficiency X) ≤
      pr n n d d (MarginGain.Answer.LinkForest p 1) +
      pr n n d d (fun X => 1 ≤ deficiency X ∧ ¬ MarginGain.Answer.LinkForest p 1 X) :=
    pr_or fun X _ h => or_iff_not_imp_left.2 fun h' => ⟨h, h'⟩
  refine split.trans ((add_le_add up rem).trans ?_)
  rw [add_mul, add_div]
  have pow := pow_le_pow_right₀ n1 (show 2 ≤ 16 by decide)
  gcongr

end MarginPoly

#print axioms MarginPoly.poly_rate
