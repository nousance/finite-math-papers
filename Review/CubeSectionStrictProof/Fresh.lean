module

public import Review.CubeSectionRateProof.Expose
public import Review.CubeSectionThresholdProof.Width
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section
/-! # The bound for fresh inputs -/

noncomputable section
namespace CubeStrict
open Finset
open scoped Classical

/-- Nonzero coefficients: a value is attained on at most a middle binomial coefficient of sets. -/
lemma level_card {κ : Type*} [Fintype κ] (f : κ → ℝ) (hf : ∀ i, f i ≠ 0) (c : ℝ) :
    #((univ : Finset (Finset κ)).filter fun S => ∑ i ∈ S, f i = c) ≤
      (Fintype.card κ).choose (Fintype.card κ / 2) := by
  set 𝒜 := (univ : Finset (Finset κ)).filter fun S => ∑ i ∈ S, f i = c
  set N : Finset κ := univ.filter fun i => f i < 0
  have hsum : ∀ S : Finset κ, ∑ i ∈ symmDiff S N, |f i| = ∑ i ∈ S, f i - ∑ i ∈ N, f i := by
    intro S
    have h1 : ∀ X : Finset κ, ∀ g : κ → ℝ, ∑ i ∈ X, g i = ∑ i, if i ∈ X then g i else 0 := by
      intro X g; rw [← sum_filter]; simp
    rw [h1, h1 S, h1 N, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i < 0
    · have : i ∈ N := by simpa [N] using hi
      by_cases hS : i ∈ S <;> simp [mem_symmDiff, this, hS, abs_of_neg hi]
    · have : i ∉ N := by simpa [N] using hi
      by_cases hS : i ∈ S <;> simp [mem_symmDiff, this, hS, abs_of_nonneg (not_lt.mp hi)]
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (𝒜.image fun S => symmDiff S N)) := by
    intro X hX Y hY hne hsub
    simp only [coe_image, Set.mem_image, mem_coe] at hX hY
    obtain ⟨S, hS, rfl⟩ := hX
    obtain ⟨S', hS', rfl⟩ := hY
    have h1 := hsum S
    have h2 := hsum S'
    rw [(mem_filter.mp hS).2] at h1
    rw [(mem_filter.mp hS').2, ← h1] at h2
    obtain ⟨i, hi, hi'⟩ := exists_of_ssubset (hsub.ssubset_of_ne hne)
    have h3 := sum_lt_sum_of_subset hsub hi hi' (f := fun i => |f i|) (abs_pos.mpr (hf i))
      (fun _ _ _ => abs_nonneg _)
    linarith
  have := hanti.sperner
  rwa [card_image_of_injective _ (symmDiff_left_injective N)] at this

/-- A form with nonzero coefficients takes a value in `{0,1}` at most `C(m+1, ⌊(m+1)/2⌋)` times. -/
lemma pass_card {κ : Type*} [Fintype κ] (f : κ → ℝ) (hf : ∀ i, f i ≠ 0) (c : ℝ) :
    #((univ : Finset (Finset κ)).filter fun S => c + ∑ i ∈ S, f i = 0 ∨ c + ∑ i ∈ S, f i = 1) ≤
      (Fintype.card κ + 1).choose ((Fintype.card κ + 1) / 2) := by
  let g : Option κ → ℝ := fun o => o.elim (-1) f
  have h := level_card g (by rintro (_ | i); · simp [g]
                             · exact hf i) (-c)
  rw [Fintype.card_option] at h
  refine le_trans ?_ h
  refine card_le_card_of_injOn (fun S => if c + ∑ i ∈ S, f i = 1 then insertNone S else S.map .some) ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
    by_cases h1 : c + ∑ i ∈ S, f i = 1
    · rw [ite_eq_left h1, Finset.sum_insertNone]
      simp only [g, Option.elim]; linarith
    · rw [ite_eq_right h1, sum_map]
      have := hS.resolve_right h1
      simp only [g, Function.Embedding.some_apply, Option.elim]; linarith
  · intro S _ S' _ h
    have key : ∀ S : Finset κ, eraseNone (if c + ∑ i ∈ S, f i = 1 then insertNone S else S.map .some) = S := by
      intro S; split_ifs
      · exact eraseNone_insertNone S
      · exact eraseNone_map_some S
    rw [← key S, ← key S']
    exact congrArg _ h

lemma central_sq (j : ℕ) (hj : 1 ≤ j) :
    (j+1).centralBinom^2 * (2*j+5) ≤ 4 * 4^(2*j+1) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have h := Nat.succ_mul_centralBinom_succ (j+1)
    have h2 : (j+2)^2 * ((j+1+1).centralBinom^2 * (2*(j+1)+5)) =
        (2*(2*(j+1)+1))^2 * (j+1).centralBinom^2 * (2*(j+1)+5) := by
      rw [← mul_pow (2*(2*(j+1)+1)), ← h]; ring
    have h3 : (2*j+3)^2*(2*j+7) ≤ (2*j+4)^2*(2*j+5) := by ring_nf; omega
    refine le_of_mul_le_mul_left (a := (j+2)^2) ?_ (by positivity)
    rw [h2]
    calc (2*(2*(j+1)+1))^2 * (j+1).centralBinom^2 * (2*(j+1)+5)
        = 4 * (j+1).centralBinom^2 * ((2*j+3)^2*(2*j+7)) := by ring
      _ ≤ 4 * (j+1).centralBinom^2 * ((2*j+4)^2*(2*j+5)) := Nat.mul_le_mul_left _ h3
      _ = 16 * (j+2)^2 * ((j+1).centralBinom^2 * (2*j+5)) := by ring
      _ ≤ 16 * (j+2)^2 * (4 * 4^(2*j+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show 2*(j+1)+1 = 2*j+1+2 by ring, pow_add]; ring

/-- `2^(-m) C(m+1, ⌊(m+1)/2⌋) ≤ (1 + m/4)^(-1/2)`, squared. -/
lemma choose_sq (m : ℕ) (hm : 2 ≤ m) : ((m+1).choose ((m+1)/2))^2 * (4+m) ≤ 4 * 4^m := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hj : 1 ≤ j := by omega
    have h := central_sq j hj
    have h1 : (j+1).centralBinom = 2 * (2*j+1).choose j := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2*(j+1) = 2*j+1+1 by ring, Nat.choose_succ_succ,
        Nat.choose_symm_half]; ring
    rw [show (2*j+1)/2 = j by omega]
    rw [h1, mul_pow, pow_succ 4 (2*j)] at h
    have : (2*j+1).choose j ^2 * (4+2*j) ≤ (2*j+1).choose j ^2 * (2*j+5) := Nat.mul_le_mul_left _ (by omega)
    linarith
  · have hj : 1 ≤ j := by omega
    have h := central_sq j hj
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [show (2*j+1+1)/2 = j+1 by omega, show 2*j+1+1 = 2*(j+1) by ring]
    have : 4 + (2*j+1) = 2*j+5 := by ring
    rw [this]; exact h

end CubeStrict
