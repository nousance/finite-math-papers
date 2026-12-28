module

public import Review.ExpansionProof.CubeRates
public import Review.ExpansionProof.CubeTarget
public import Review.ExpansionProof.PairFormula

@[expose] public section

/-!
# Corollary 10. Typical and expected cube-section sizes

The number of rows is m, so the ambient dimension is m+1. Choose the
lower bound on individual sign probabilities after obtaining a common
strict base for both square estimates and the rectangular pair formula.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open scoped Classical

theorem cube_gap (gap : SquareGap) : CubeGap := by
  intro T hT
  obtain ⟨w₁, c₁, hw₁, hc₁, hc₁', h₁⟩ := gap (2*T) (by positivity)
  obtain ⟨w₂, c₂, hw₂, hc₂, hc₂', h₂⟩ := pairFormula_two gap (2*T) (by positivity)
  obtain ⟨w₃, c₃, hw₃, hc₃, hc₃', h₃⟩ := pairFormula_rect gap T hT
  let d := max c₁ (max c₂ c₃)
  have hd₁ : c₁ ≤ d := le_max_left _ _
  have hd₂ : c₂ ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hd₃ : c₃ ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have hd := hc₁.trans_le hd₁
  obtain ⟨a, hda, ha'⟩ := exists_between (show d < 1/2 from max_lt hc₁' (max_lt hc₂' hc₃'))
  have ha := hd.trans hda
  obtain ⟨c, hc, hc', hrate⟩ := Cube.error_rate hd hda ha'
  refine ⟨min (min w₁ w₂) (min w₃ ((1/2-a)/2)), c,
    lt_min (lt_min hw₁ hw₂) (lt_min hw₃ (by linarith)), hc, hc', ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h₁, (tendsto_add_atTop_nat 1).eventually h₂,
    h₃, Cube.sign_lower T ha ha', hrate, eventually_ge_atTop 1]
    with m hs ht hr hl he hm ρ δ hρ hρ' hδ
  simp only [le_min_iff] at hρ'
  have hδ' : ((m+1 : ℕ) : ℝ) * δ^2 ≤ 2*T := by
    rw [Nat.cast_add, Nat.cast_one]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_right hm' (sq_nonneg δ)]
  obtain ⟨hp, hn⟩ := hl ρ δ hρ hρ'.2.2 hδ
  obtain ⟨hpairs, hf, hcols⟩ := hr ρ δ hρ hρ'.2.1 hδ
  obtain ⟨hprob, hmean⟩ := Cube.transfer hd ha hρ hp hn
    ((hs ρ δ hρ hρ'.1.1 hδ').trans (pow_le_pow_left₀ hc₁.le hd₁ _))
    ((ht ρ δ hρ hρ'.1.2 hδ').trans (pow_le_pow_left₀ hc₂.le hd₂ _))
    (hpairs.trans (pow_le_pow_left₀ hc₃.le hd₃ _)) hf hcols
  exact ⟨hprob.trans he, by rw [mul_assoc ((2 : ℝ)^m)]; exact hmean.trans he⟩

theorem Cube.fair_X {m l : ℕ} {x : Sample m l} (hx : weight 0 (1/2) (1/2) x ≠ 0) :
    cubeX x = 2*m := by
  have hz (i j) : x j i ≠ 0 := by
    intro hj
    apply hx
    apply prod_eq_zero (mem_univ j)
    apply prod_eq_zero (mem_univ i)
    rw [hj]
    rfl
  simp [cubeX, zeroFreeRows, hz]

theorem fair_cube_gap (gap : SquareGap) : FairCubeGap := by
  obtain ⟨w, c, hw, hc, hc', h⟩ := cube_gap gap 0 le_rfl
  refine ⟨c, hc, hc', h.mono ?_⟩
  intro m hm
  obtain ⟨hp, he⟩ := hm 0 0 le_rfl hw.le (by simp)
  have heq : prob 0 (1/2) (1/2) (fun x : Sample m (m+1) => cubeS x ≠ 2*m) =
      prob 0 (1/2) (1/2) (fun x : Sample m (m+1) => cubeS x ≠ cubeX x) := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : weight 0 (1/2) (1/2) x = 0
    · simp only [hx, ite_self]
    · simp [Cube.fair_X hx]
  rw [heq]
  have hmain : 2 * (m : ℝ) * (1-0)^(m+1) +
      2^m * (Nat.choose (m+1) 2 : ℝ) * (pairPlus 0 0 ^ m + pairMinus 0 0 ^ m) =
      (m : ℝ) * (m+3) := by
    have hplus : pairPlus 0 0 = 1/2 := by norm_num [pairPlus_eq]
    have hminus : pairMinus 0 0 = 1/2 := by norm_num [pairMinus_eq]
    have ht : (2 : ℝ)^m * (1/2 : ℝ)^m = 1 := by rw [← mul_pow]; norm_num
    rw [hplus, hminus, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, sub_zero, one_pow]
    linear_combination ((m : ℝ)+1)*m * ht
  rw [hmain] at he
  exact ⟨by simpa only [pos, neg, sub_zero, one_mul, add_zero] using hp, he⟩

end FiniteMath.Boundary
end
