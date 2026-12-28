module

public import Review.RareZero.Mask.Concentration
public import Review.NearFair.Compressible.SmallBall
public import Review.NearFair.Structured

@[expose] public section

/-!
# Large-coordinate small-ball bounds for actual ternary sums

The mask decomposition transfers the checked fair-sign antichain bound.
For `k` prescribed coordinates, the good-mask probability is exactly
`(1-ρ)^k`. At one and three coordinates this gives Lemma 4.1_Z, including
its constants `(1+ρ)/2` and `3/8+2ρ`.
-/

namespace RareZero

open Finset Tikhomirov

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact probability that all coordinates of a fixed set are kept. -/
theorem prob_retains_set (q : ℝ) (S : Finset ι) :
    prob (bernVec q ι) (fun θ => ∀ i ∈ S, θ i = true) = q ^ S.card := by
  classical
  have h := NearFair.prob_piW_forall (fun _ : ι => bern q)
    (fun i b => i ∈ S → b = true)
  change prob (bernVec q ι) (fun θ => ∀ i ∈ S, θ i = true) =
    ∏ i, prob (bern q) (fun b => i ∈ S → b = true) at h
  rw [h]
  calc (∏ i, prob (bern q) (fun b => i ∈ S → b = true)) =
      (∏ i, if i ∈ S then q else 1) := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [prob, ind, bern, hi]
    _ = q ^ S.card := by rw [Fintype.prod_ite_mem, prod_const]

omit [DecidableEq ι] in
theorem ternarySum_retained_eq_signSum (x : ι → ℝ) (θ b : ι → Bool) :
    ternarySum x (retainedVector θ b) =
      NearFair.TailSmallBall.signSum (fun i => if θ i then x i else 0) b := by
  apply sum_congr rfl
  intro i _
  cases hθ : θ i <;> cases hb : b i <;>
    simp [retainedVector, hθ, hb]

/-- A finite-set form of ternary Littlewood-Offord transference. No
exceptional-outcome or conditional-law assumption appears in the input. -/
theorem ternaryLevy_le_retained_choose {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (S : Finset ι) (hS : S.Nonempty)
    (hx : ∀ i ∈ S, t < |x i|) :
    ternaryLevy ρ x t ≤
      1 - (1 - (S.card.choose (S.card / 2) : ℝ) * (1 / 2) ^ S.card) *
        (1 - ρ) ^ S.card := by
  let u : ℝ := (S.card.choose (S.card / 2) : ℝ) * (1 / 2) ^ S.card
  let Good : (ι → Bool) → Prop := fun θ => ∀ i ∈ S, θ i = true
  have hgood (θ : ι → Bool) (hθ : Good θ) :
      levy (bernVec (1 / 2) ι) (fun b => ternarySum x (retainedVector θ b)) t ≤ u := by
    simp_rw [ternarySum_retained_eq_signSum]
    exact NearFair.Compressible.signLevy_le_choose
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : 1 - (1 / 2 : ℝ) ≤ 1 / 2)
      (fun i => if θ i then x i else 0) S hS (fun i hi => by simpa [hθ i hi] using hx i hi)
  have hmask := isLaw_bernVec (sub_nonneg.mpr hρ1) (by linarith : 1 - ρ ≤ 1) ι
  have hbad : prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) = 1 - (1 - ρ) ^ S.card := by
    rw [hmask.prob_not]
    exact congrArg (fun z : ℝ => 1 - z) (prob_retains_set (1 - ρ) S)
  calc ternaryLevy ρ x t ≤ u + (1 - u) * prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) :=
        ternaryLevy_le_good_sign_mask hρ0 hρ1 x t Good hgood
    _ = 1 - (1 - (S.card.choose (S.card / 2) : ℝ) * (1 / 2) ^ S.card) *
          (1 - ρ) ^ S.card := by rw [hbad]; dsimp [u]; ring

/-- Lemma 4.1_Z for one large coordinate. -/
theorem ternaryLevy_le_of_one_large {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (i : ι) (hi : t < |x i|) :
    ternaryLevy ρ x t ≤ (1 + ρ) / 2 := by
  have h := ternaryLevy_le_retained_choose hρ0 hρ1 x {i} (singleton_nonempty i)
    (fun j hj => by simpa only [mem_singleton.mp hj] using hi)
  norm_num at h
  linarith

/-- Exact good-mask version of Lemma 4.1_Z for three large coordinates. -/
theorem ternaryLevy_le_of_three_large_exact {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (S : Finset ι) (hS : S.card = 3)
    (hx : ∀ i ∈ S, t < |x i|) :
    ternaryLevy ρ x t ≤ 1 - (5 / 8) * (1 - ρ) ^ 3 := by
  have h := ternaryLevy_le_retained_choose hρ0 hρ1 x S (card_pos.mp (by omega)) hx
  norm_num [hS] at h
  exact h

/-- Lemma 4.1_Z with the constant used in the rare-zero note. -/
theorem ternaryLevy_le_of_three_large {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (S : Finset ι) (hS : S.card = 3)
    (hx : ∀ i ∈ S, t < |x i|) :
    ternaryLevy ρ x t ≤ 3 / 8 + 2 * ρ := by
  refine (ternaryLevy_le_of_three_large_exact hρ0 hρ1 x S hS hx).trans ?_
  have hpoly : 0 ≤ ρ ^ 2 * (3 - ρ) :=
    mul_nonneg (sq_nonneg ρ) (by linarith)
  nlinarith

end

end RareZero
