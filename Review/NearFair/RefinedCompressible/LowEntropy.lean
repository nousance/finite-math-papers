module

public import Review.NearFair.RefinedCompressible.Main
public import Review.NearFair.Fiber

@[expose] public section

/-! # Finite low-entropy column-pattern families -/

namespace NearFair.RefinedCompressible

open Finset Tikhomirov Compressible TailSmallBall

noncomputable section

def patternRate (h : ℝ) : ℝ := (64 : ℝ) ^ (1 / 100 : ℝ) * (1 / 64 + (63 / 64) * h)

def MostPatterns {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    (A : Finset Ω) (W : Fin n → Ω) : Prop :=
  ((univ.filter fun j => W j ∉ A).card : ℝ) ≤ (n : ℝ) / 100

theorem patternRate_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ patternRate h := by
  unfold patternRate
  positivity

theorem patternRate_mono {h h' : ℝ} (hh : h ≤ h') : patternRate h ≤ patternRate h' := by
  unfold patternRate
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem patternWeight_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : IsLaw μ) (A : Finset Ω) :
    (∑ x, μ x * (if x ∈ A then 1 else (1 / 64 : ℝ))) =
      1 / 64 + (63 / 64) * prob μ (fun x => x ∈ A) := by
  calc (∑ x, μ x * (if x ∈ A then 1 else (1 / 64 : ℝ))) =
        (1 / 64) * (∑ x, μ x) + (63 / 64) * prob μ (fun x => x ∈ A) := by
          unfold prob
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro x _
          by_cases hx : x ∈ A <;> simp [ind, hx] <;> ring
    _ = _ := by rw [hμ.sum_one, mul_one]

theorem patternWeight_lower {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Finset Ω) {n : ℕ} (W : Fin n → Ω) :
    ind (MostPatterns A W) ≤ ((64 : ℝ) ^ (1 / 100 : ℝ)) ^ n *
      ∏ j, (if W j ∈ A then 1 else (1 / 64 : ℝ)) := by
  classical
  have hw : (∏ j, if W j ∈ A then 1 else (1 / 64 : ℝ)) =
      (1 / 64 : ℝ) ^ (univ.filter fun j => W j ∉ A).card := by
    simp [prod_ite]
  by_cases hW : MostPatterns A W
  · rw [ind_of hW, hw]
    have hp : (64 : ℝ) ^ (univ.filter fun j => W j ∉ A).card ≤
        ((64 : ℝ) ^ (1 / 100 : ℝ)) ^ n := by
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      change ((univ.filter fun j => W j ∉ A).card : ℝ) ≤ (n : ℝ) / 100 at hW
      linarith
    have he : (64 : ℝ) ^ (univ.filter fun j => W j ∉ A).card *
        (1 / 64 : ℝ) ^ (univ.filter fun j => W j ∉ A).card = 1 := by
      rw [← mul_pow]
      norm_num
    calc (1 : ℝ) = (64 : ℝ) ^ (univ.filter fun j => W j ∉ A).card *
          (1 / 64 : ℝ) ^ (univ.filter fun j => W j ∉ A).card := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  · rw [ind_of_not hW, hw]
    positivity

theorem prob_mostPatterns_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : IsLaw μ) {h : ℝ} (_hh : 0 ≤ h) (A : Finset Ω)
    (hA : prob μ (fun x => x ∈ A) ≤ h) (n : ℕ) :
    prob (piW (fun _ : Fin n => μ)) (MostPatterns A) ≤ patternRate h ^ n := by
  classical
  let f : Ω → ℝ := fun x => if x ∈ A then 1 else 1 / 64
  let q : ℝ := ((64 : ℝ) ^ (1 / 100 : ℝ)) ^ n
  have hf : ∀ x, 0 ≤ f x := by intro x; dsimp [f]; split_ifs <;> norm_num
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : (∑ x, μ x * f x) ≤ 1 / 64 + (63 / 64) * h := by
    dsimp [f]
    rw [patternWeight_sum μ hμ A]
    linarith
  have hsum0 : 0 ≤ ∑ x, μ x * f x := sum_nonneg fun x _ => mul_nonneg (hμ.nonneg x) (hf x)
  calc prob (piW (fun _ : Fin n => μ)) (MostPatterns A)
      ≤ ∑ W, piW (fun _ : Fin n => μ) W * (q * ∏ j, f (W j)) :=
        sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (patternWeight_lower A W)
          (piW_nonneg (fun _ x => hμ.nonneg x) W)
    _ = q * (∑ W, piW (fun _ : Fin n => μ) W * ∏ j, f (W j)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ = q * (∑ x, μ x * f x) ^ n := by
        rw [sum_piW_mul_prod]
        simp only [prod_const, card_univ, Fintype.card_fin]
    _ ≤ q * (1 / 64 + (63 / 64) * h) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum n) hq
    _ = patternRate h ^ n := by unfold patternRate; rw [mul_pow]

def UniqueCoordinate {ι : Type*} [Fintype ι] (A : Finset (ι → Bool)) : Prop :=
  ∃ i : ι, ∀ x ∈ A, ∀ y ∈ A, (∀ j, j ≠ i → x j = y j) → x = y

theorem uniqueCoordinate_prob_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (ι → Bool))
    (hA : UniqueCoordinate A) : prob (bernVec p ι) (fun x => x ∈ A) ≤ max p (1 - p) := by
  classical
  obtain ⟨i, hi⟩ := hA
  have h := prob_piW_le_of_unique_fibers (h := max p (1 - p)) (fun _ : ι => bern p)
    (fun _ => isLaw_bern hp0 hp1) (fun j => j = i) (fun x => x ∈ A)
    (hp0.trans (le_max_left _ _))
    (fun _ _ b => by cases b; exact le_max_right _ _; exact le_max_left _ _)
    (fun x y hx hy hxy => hi x hx y hy hxy)
  simpa only [bernVec, Fintype.card_subtype_eq, pow_one] using h

def LowEntropyFamily {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (W : Fin n → ι → Bool) : Prop :=
  ∃ A : Finset (ι → Bool), UniqueCoordinate A ∧ MostPatterns A W

theorem prob_lowEntropyFamily_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    prob (bernMat p (Fin n) ι) LowEntropyFamily ≤
      (2 : ℝ) ^ (2 ^ Fintype.card ι) * patternRate (max p (1 - p)) ^ n := by
  classical
  have hlaw := isLaw_bernMat hp0 hp1 (Fin n) ι
  have hpoint (A : Finset (ι → Bool)) :
      prob (bernMat p (Fin n) ι) (fun W => UniqueCoordinate A ∧ MostPatterns A W) ≤
        patternRate (max p (1 - p)) ^ n := by
    by_cases hA : UniqueCoordinate A
    · exact (prob_mono hlaw.nonneg (fun _ h => h.2)).trans
        (prob_mostPatterns_le (bernVec p ι) (isLaw_bernVec hp0 hp1 ι)
          (hp0.trans (le_max_left _ _)) A (uniqueCoordinate_prob_le hp0 hp1 A hA) n)
    · simpa [prob, ind, hA] using
        pow_nonneg (patternRate_nonneg (hp0.trans (le_max_left p (1 - p)))) n
  calc prob (bernMat p (Fin n) ι) LowEntropyFamily
      ≤ ∑ A : Finset (ι → Bool), prob (bernMat p (Fin n) ι)
        (fun W => UniqueCoordinate A ∧ MostPatterns A W) := by
          change prob (bernMat p (Fin n) ι) (fun W => ∃ A, UniqueCoordinate A ∧ MostPatterns A W) ≤ _
          simpa only [mem_univ, true_and] using
            prob_exists_le hlaw.nonneg (univ : Finset (Finset (ι → Bool)))
              (fun A W => UniqueCoordinate A ∧ MostPatterns A W)
    _ ≤ ∑ _A : Finset (ι → Bool), patternRate (max p (1 - p)) ^ n :=
      sum_le_sum fun A _ => hpoint A
    _ = _ := by simp

theorem patternRate_second_le : patternRate ((101 : ℝ) / 200) ≤ (107 : ℝ) / 200 := by
  apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by norm_num)
  rw [patternRate, mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem patternRate_third_le : patternRate ((501 : ℝ) / 1000) ≤ (531 : ℝ) / 1000 := by
  apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by norm_num)
  rw [patternRate, mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
  norm_num

end

end NearFair.RefinedCompressible
