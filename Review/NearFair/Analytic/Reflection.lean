module

public import Review.NearFair.Analytic.Kernel

@[expose] public section

/-!
# Reflection to the full near-fair window

Complementing every bit exchanges `p` and `1-p`. The concentration
threshold is unchanged, and the shifted matrix changes by an overall
minus sign after replacing `s` by `-1-s`.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset

noncomputable section

def flipVec (ι : Type*) : (ι → Bool) ≃ (ι → Bool) where
  toFun b := fun i => !(b i)
  invFun b := fun i => !(b i)
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

def flipMat (ι κ : Type*) : (ι → κ → Bool) ≃ (ι → κ → Bool) where
  toFun A := fun i j => !(A i j)
  invFun A := fun i j => !(A i j)
  left_inv A := by funext i j; simp
  right_inv A := by funext i j; simp

theorem bern_flip (p : ℝ) (b : Bool) : bern (1 - p) (!b) = bern p b := by
  cases b <;> simp [bern]

theorem bernVec_flip {ι : Type*} [Fintype ι] (p : ℝ) (b : ι → Bool) :
    bernVec (1 - p) ι (flipVec ι b) = bernVec p ι b := by
  apply prod_congr rfl
  intro i _
  exact bern_flip p (b i)

theorem bernMat_flip {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ) (A : ι → κ → Bool) :
    bernMat (1 - p) ι κ (flipMat ι κ A) = bernMat p ι κ A := by
  apply prod_congr rfl
  intro i _
  exact bernVec_flip p (A i)

theorem prob_bernVec_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (E : (ι → Bool) → Prop) :
    prob (bernVec p ι) (fun b => E (flipVec ι b)) = prob (bernVec (1 - p) ι) E :=
  Reduction.prob_comp_equiv (flipVec ι) (bernVec_flip p) E

theorem prob_bernMat_flip {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : ℝ) (E : (ι → κ → Bool) → Prop) :
    prob (bernMat p ι κ) (fun A => E (flipMat ι κ A)) = prob (bernMat (1 - p) ι κ) E :=
  Reduction.prob_comp_equiv (flipMat ι κ) (bernMat_flip p) E

theorem bsum_flip {ι : Type*} [Fintype ι] (x : ι → ℝ) (b : ι → Bool) :
    bsum x (flipVec ι b) = -bsum x b + ∑ i, x i := by
  simp only [bsum, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : b i <;> simp [flipVec, bit, h]

/-- The Bernoulli concentration function is unchanged by bias reflection. -/
theorem bernLevy_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (x : ι → ℝ) (t : ℝ) : bernLevy (1 - p) x t = bernLevy p x t := by
  have he : bernLevy (1 - p) x t =
      levy (bernVec p ι) (fun b => bsum x (flipVec ι b)) t := by
    unfold bernLevy levy
    congr 1
    funext lam
    exact (prob_bernVec_flip p (fun b => |bsum x b - lam| ≤ t)).symm
  rw [he]
  simp only [bsum_flip]
  rw [levy_add_const]
  simpa only [neg_one_mul, abs_neg, abs_one, one_mul, bernLevy] using
    levy_const_mul (bernVec p ι) (bsum x) (c := -1) (by norm_num) t

theorem threshold_flip {n : ℕ} (p : ℝ) (x : Fin n → ℝ) (L : ℝ) :
    threshold (1 - p) x L = threshold p x L := by
  simp only [threshold, bernLevy_flip]

theorem shiftMat_flip {m n : ℕ} (s : ℝ) (A : Fin m → Fin n → Bool) :
    shiftMat (-1 - s) (flipMat (Fin m) (Fin n) A) = -shiftMat s A := by
  funext i j
  cases h : A i j <;> simp [shiftMat, flipMat, bit, h] <;> ring

theorem badThreshold_flip {m n : ℕ} (p s L δ ν b : ℝ) (A : Fin m → Fin n → Bool) :
    NearFair.Rectangular.BadThreshold (1 - p) (-1 - s) L δ ν b
      (flipMat (Fin m) (Fin n) A) ↔
        NearFair.Rectangular.BadThreshold p s L δ ν b A := by
  simp only [NearFair.Rectangular.BadThreshold, threshold_flip, shiftMat_flip,
    Matrix.neg_mulVec, neg_eq_zero]

theorem prob_badThreshold_flip {m n : ℕ} (p s L δ ν b : ℝ) :
    prob (bernMat p (Fin m) (Fin n)) (NearFair.Rectangular.BadThreshold p s L δ ν b) =
      prob (bernMat (1 - p) (Fin m) (Fin n))
        (NearFair.Rectangular.BadThreshold (1 - p) (-1 - s) L δ ν b) := by
  have h := prob_bernMat_flip p (NearFair.Rectangular.BadThreshold (1 - p) (-1 - s) L δ ν b
    (m := m) (n := n))
  simpa only [badThreshold_flip] using h

/-- **Proposition B″ on a fixed symmetric bias window.** This is an
unconditional consequence of the completed Tikhomirov formalization.
The same `L` works for every bounded row deficit and every exponential
error requested after `L` and the window have been fixed. -/
theorem kernel_threshold_symmetric {δ ν η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) (hη : 0 < η) :
    ∃ w L : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ 1 ≤ L ∧ ∀ j : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n m : ℕ, n₀ ≤ n → m ≤ n → n - m ≤ j →
        ∀ p : ℝ, |p - 1 / 2| ≤ w →
        ∀ s : ℝ, -1 ≤ s → s ≤ 0 →
          prob (bernMat p (Fin m) (Fin n))
            (NearFair.Rectangular.BadThreshold p s L δ ν (1 / 2 + η)) ≤ ξ ^ n := by
  obtain ⟨w, L, hw, hwcap, hL, hK⟩ := kernel_threshold hδ hδ1 hν hν1 hη
  refine ⟨w, L, hw, hwcap, hL, ?_⟩
  intro j ξ hξ
  obtain ⟨n₀, hn₀, hK⟩ := hK j ξ hξ
  refine ⟨n₀, hn₀, ?_⟩
  intro n m hn hmn hdef p hp s hs0 hs1
  obtain ⟨hplo, hphi⟩ := abs_le.mp hp
  by_cases hphalf : p ≤ 1 / 2
  · exact hK n m hn hmn hdef p (by linarith only [hplo]) hphalf s hs0 hs1
  · rw [prob_badThreshold_flip]
    exact hK n m hn hmn hdef (1 - p) (by linarith only [hphi])
      (by linarith only [hphalf]) (-1 - s) (by linarith only [hs1]) (by linarith only [hs0])

end

end FiniteMath.NearFair.Analytic
