module

public import Review.NearFair.TailSmallBall
public import Review.Tikhomirov.Compressible.Bridge

@[expose] public section

/-!
# Large-coordinate and net-point small-ball bounds

The finite antichain bound is valid at every bias. On a selected set of
coordinates, compare the biased product with the fair product, keeping the
complementary coordinates at their original law. This gives the exact factor
`choose(k, floor(k/2)) max(p,1-p)^k` without conditioning assumptions.
-/

namespace NearFair.Compressible

open Finset Tikhomirov TailSmallBall

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bernoulli_Ico_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) (w : ι → ℝ) (S : Finset ι)
    {r : ℝ} (hw : ∀ i ∈ S, r ≤ |w i|) (x : ℝ) :
    ∑ v : ι → Bool, Rogozin.wt p v *
      (if x ≤ Rogozin.bsum w v ∧ Rogozin.bsum w v < x + r then 1 else 0) ≤
        ((S.card.choose (S.card / 2) : ℕ) : ℝ) * h ^ S.card := by
  classical
  let μ : ι → Bool → ℝ := fun i b => if i ∈ S then 1 / 2 else Rogozin.bw p b
  have hh : 0 ≤ h := hp0.trans hph
  have hμ0 : ∀ i b, 0 ≤ μ i b := by
    intro i b
    dsimp [μ]
    split_ifs
    · norm_num
    · exact Rogozin.bw_nonneg hp0 hp1 b
  have hμ1 : ∀ i, μ i true + μ i false = 1 := by
    intro i
    by_cases hi : i ∈ S <;> norm_num [μ, hi, Rogozin.bw]
  have hweight : ∀ v : ι → Bool,
      Rogozin.wt p v ≤ (2 * h) ^ S.card * Rogozin.pmass μ v := by
    intro v
    have hpoint : ∀ i, Rogozin.bw p (v i) ≤
        (if i ∈ S then 2 * h else 1) * μ i (v i) := by
      intro i
      by_cases hi : i ∈ S
      · cases v i <;> norm_num [μ, hi, Rogozin.bw] <;> linarith
      · simp [μ, hi]
    calc Rogozin.wt p v = ∏ i, Rogozin.bw p (v i) := rfl
      _ ≤ ∏ i, (if i ∈ S then 2 * h else 1) * μ i (v i) :=
        prod_le_prod₀ (fun i _ => Rogozin.bw_nonneg hp0 hp1 (v i)) (fun i _ => hpoint i)
      _ = (2 * h) ^ S.card * Rogozin.pmass μ v := by
        rw [prod_mul_distrib, Fintype.prod_ite_mem, prod_const]
        rfl
  have hfair := Rogozin.pmass_Ico_le hμ0 hμ1 S
    (fun i hi b => by simp [μ, hi]) hw x
  calc (∑ v : ι → Bool, Rogozin.wt p v *
          (if x ≤ Rogozin.bsum w v ∧ Rogozin.bsum w v < x + r then 1 else 0))
      ≤ ∑ v : ι → Bool, ((2 * h) ^ S.card * Rogozin.pmass μ v) *
          (if x ≤ Rogozin.bsum w v ∧ Rogozin.bsum w v < x + r then 1 else 0) := by
        apply sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_right (hweight v)
        split_ifs <;> norm_num
    _ = (2 * h) ^ S.card * (∑ v : ι → Bool, Rogozin.pmass μ v *
          (if x ≤ Rogozin.bsum w v ∧ Rogozin.bsum w v < x + r then 1 else 0)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        ring
    _ ≤ (2 * h) ^ S.card * Rogozin.halfChoose S.card :=
      mul_le_mul_of_nonneg_left hfair (pow_nonneg (mul_nonneg (by norm_num) hh) _)
    _ = ((S.card.choose (S.card / 2) : ℕ) : ℝ) * h ^ S.card := by
      rw [Rogozin.halfChoose, mul_pow]
      field_simp

theorem bernLevy_le_choose {p h r t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) (w : ι → ℝ) (S : Finset ι)
    (hw : ∀ i ∈ S, r ≤ |w i|) (hrt : 2 * t < r) :
    bernLevy p w t ≤ ((S.card.choose (S.card / 2) : ℕ) : ℝ) * h ^ S.card := by
  apply levy_le
  intro a
  rw [Rogozin.prob_bernVec_abs]
  calc (∑ v : ι → Bool, Rogozin.wt p v *
          (if |Rogozin.bsum w v - a| ≤ t then 1 else 0))
      ≤ ∑ v : ι → Bool, Rogozin.wt p v *
          (if a - t ≤ Rogozin.bsum w v ∧ Rogozin.bsum w v < a - t + r then 1 else 0) := by
        apply sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ (Rogozin.wt_nonneg hp0 hp1 v)
        split_ifs with h1 h2 h2
        · norm_num
        · obtain ⟨hl, hu⟩ := abs_le.mp h1
          exact False.elim (h2 ⟨by linarith, by linarith⟩)
        · norm_num
        · norm_num
    _ ≤ _ := bernoulli_Ico_le hp0 hp1 hph hqh w S hw (a - t)

/-- Finite biased Littlewood-Offord estimate at the radius used by the note. -/
theorem signLevy_le_choose {p h t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) (w : ι → ℝ) (S : Finset ι)
    (hS : S.Nonempty) (hw : ∀ i ∈ S, t < |w i|) :
    signLevy p w t ≤ ((S.card.choose (S.card / 2) : ℕ) : ℝ) * h ^ S.card := by
  let r := S.inf' hS (fun i => |w i|)
  have hrt : t < r := (Finset.lt_inf'_iff hS).mpr hw
  have hwr : ∀ i ∈ S, r ≤ |w i| := fun i hi => Finset.inf'_le _ hi
  rw [signLevy_eq_bernLevy]
  exact bernLevy_le_choose hp0 hp1 hph hqh w S hwr (by linarith)

theorem signLevy_le_of_one_large {p h t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) (w : ι → ℝ)
    (i : ι) (hi : t < |w i|) : signLevy p w t ≤ h := by
  have hbound := signLevy_le_choose hp0 hp1 hph hqh w {i} (singleton_nonempty i)
    (fun j hj => by simpa only [mem_singleton.mp hj] using hi)
  norm_num at hbound
  exact hbound

theorem signLevy_le_of_three_large {p h t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) (w : ι → ℝ)
    (S : Finset ι) (hS : S.card = 3) (hw : ∀ i ∈ S, t < |w i|) :
    signLevy p w t ≤ 3 * h ^ 3 := by
  have hbound := signLevy_le_choose hp0 hp1 hph hqh w S
    (card_pos.mp (by omega)) hw
  norm_num [hS] at hbound
  exact hbound

end

end NearFair.Compressible
