module

public import Review.Tikhomirov.Reduction.BernMat
public import Review.NearFair.Threshold
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Conditioning on an arbitrary deleted row

The selected normal vector is a function of the retained rows.  The deleted
row remains an independent Bernoulli sign vector.  These finite-law identities
justify the conditioning steps in the fixed-span and deleted-row arguments.
-/

namespace NearFair

open Tikhomirov Finset

noncomputable section

def dropRow {m n : ℕ} (k : Fin (m + 1)) (A : Fin (m + 1) → Fin n → Bool) :
    Fin m → Fin n → Bool := fun i => A (k.succAbove i)

def splitRow (m n : ℕ) (k : Fin (m + 1)) :
    (Fin (m + 1) → Fin n → Bool) ≃
      (Fin n → Bool) × (Fin m → Fin n → Bool) :=
  (Fin.insertNthEquiv (fun _ => Fin n → Bool) k).symm

theorem bernMat_splitRow (p : ℝ) {m n : ℕ} (k : Fin (m + 1))
    (A : Fin (m + 1) → Fin n → Bool) :
    bernMat p (Fin (m + 1)) (Fin n) A =
      bernVec p (Fin n) (A k) * bernMat p (Fin m) (Fin n) (dropRow k A) := by
  exact Fin.prod_univ_succAbove (fun i => bernVec p (Fin n) (A i)) k

theorem prob_splitRow (p : ℝ) {m n : ℕ} (k : Fin (m + 1))
    (G : (Fin m → Fin n → Bool) → (Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) (fun A => G (dropRow k A) (A k)) =
      ∑ W, bernMat p (Fin m) (Fin n) W * prob (bernVec p (Fin n)) (G W) := by
  calc prob (bernMat p (Fin (m + 1)) (Fin n)) (fun A => G (dropRow k A) (A k))
      = ∑ A, (fun z : (Fin n → Bool) × (Fin m → Fin n → Bool) =>
          bernVec p (Fin n) z.1 * bernMat p (Fin m) (Fin n) z.2 *
            ind (G z.2 z.1)) (splitRow m n k A) := by
        apply sum_congr rfl
        intro A _
        change bernMat p (Fin (m + 1)) (Fin n) A * ind (G (dropRow k A) (A k)) =
          bernVec p (Fin n) (A k) * bernMat p (Fin m) (Fin n) (dropRow k A) *
            ind (G (dropRow k A) (A k))
        rw [bernMat_splitRow]
    _ = ∑ z : (Fin n → Bool) × (Fin m → Fin n → Bool),
          bernVec p (Fin n) z.1 * bernMat p (Fin m) (Fin n) z.2 *
            ind (G z.2 z.1) := (splitRow m n k).sum_comp
              (fun z : (Fin n → Bool) × (Fin m → Fin n → Bool) =>
                bernVec p (Fin n) z.1 * bernMat p (Fin m) (Fin n) z.2 * ind (G z.2 z.1))
    _ = ∑ v, ∑ W, bernVec p (Fin n) v * bernMat p (Fin m) (Fin n) W *
          ind (G W v) := Fintype.sum_prod_type _
    _ = ∑ W, bernMat p (Fin m) (Fin n) W * prob (bernVec p (Fin n)) (G W) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro W _
        unfold prob
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        ring

theorem prob_dropRow (p : ℝ) {m n : ℕ} (k : Fin (m + 1))
    (H : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) (fun A => H (dropRow k A)) =
      prob (bernMat p (Fin m) (Fin n)) H := by
  rw [prob_splitRow p k (fun W _ => H W)]
  apply sum_congr rfl
  intro W _
  rw [Reduction.prob_const_event, Reduction.sum_bernVec, one_mul]

theorem prob_dropRow_and_le {p c : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (m + 1))
    (H : (Fin m → Fin n → Bool) → Prop)
    (G : (Fin m → Fin n → Bool) → (Fin n → Bool) → Prop)
    (hc : ∀ W, H W → prob (bernVec p (Fin n)) (G W) ≤ c) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun A => H (dropRow k A) ∧ G (dropRow k A) (A k)) ≤
      c * prob (bernMat p (Fin m) (Fin n)) H := by
  have hpt : ∀ W, prob (bernVec p (Fin n)) (fun v => H W ∧ G W v) ≤ c * ind (H W) := by
    intro W
    by_cases hH : H W
    · rw [ind_of hH, mul_one]
      exact (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg (fun _ h => h.2)).trans (hc W hH)
    · simp [prob, ind, hH]
  rw [prob_splitRow p k (fun W v => H W ∧ G W v)]
  unfold prob
  rw [mul_sum]
  apply sum_le_sum
  intro W _
  calc bernMat p (Fin m) (Fin n) W *
        (∑ v, bernVec p (Fin n) v * ind (H W ∧ G W v))
      ≤ bernMat p (Fin m) (Fin n) W * (c * ind (H W)) :=
        mul_le_mul_of_nonneg_left (hpt W) ((isLaw_bernMat hp0 hp1 _ _).nonneg W)
    _ = c * (bernMat p (Fin m) (Fin n) W * ind (H W)) := by ring

/-- The threshold event costs its own probability once; after conditioning,
the independent row costs the atom bound.  `H` can retain a further event on
the remaining matrix, as needed to multiply by a rectangular remainder. -/
theorem prob_selected_row_atom_le {p L t : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (k : Fin (m + 1)) (Y : (Fin m → Fin n → Bool) → Fin n → ℝ)
    (H B : (Fin m → Fin n → Bool) → Prop)
    (hgood : ∀ W, H W → ¬ B W → threshold p (Y W) L ≤ t) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun A => H (dropRow k A) ∧ TailSmallBall.signSum (Y (dropRow k A)) (A k) = 0) ≤
      prob (bernMat p (Fin m) (Fin n)) B +
        L * t * prob (bernMat p (Fin m) (Fin n)) H := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have hsub : ∀ A, (H (dropRow k A) ∧ TailSmallBall.signSum (Y (dropRow k A)) (A k) = 0) →
      B (dropRow k A) ∨
        (H (dropRow k A) ∧ ¬ B (dropRow k A)) ∧
          TailSmallBall.signSum (Y (dropRow k A)) (A k) = 0 := by
    intro A hA
    by_cases hB : B (dropRow k A)
    · exact Or.inl hB
    · exact Or.inr ⟨⟨hA.1, hB⟩, hA.2⟩
  have hu := (prob_mono hlaw.nonneg hsub).trans (prob_or_le hlaw.nonneg _ _)
  rw [prob_dropRow] at hu
  have hcond := prob_dropRow_and_le hp0 hp1 k (fun W => H W ∧ ¬ B W)
    (fun W v => TailSmallBall.signSum (Y W) v = 0)
    (fun W hW => sign_atom_le_of_threshold_le hp0 hp1 hL (Y W) (hgood W hW.1 hW.2) 0)
  have hmono := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
    (fun W (h : H W ∧ ¬ B W) => h.1)
  have hm := mul_le_mul_of_nonneg_left hmono (mul_nonneg (by linarith : 0 ≤ L) ht)
  linarith

end

end NearFair
