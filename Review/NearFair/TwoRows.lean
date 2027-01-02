module

public import Review.NearFair.Conditioning

@[expose] public section

/-! # The product bound for two independently exposed rows -/

namespace NearFair

open Tikhomirov Finset

noncomputable section

def dropTwo {m n : ℕ} (k : Fin (m + 2)) (l : Fin (m + 1))
    (A : Fin (m + 2) → Fin n → Bool) : Fin m → Fin n → Bool :=
  dropRow l (dropRow k A)

theorem prob_dropTwo (p : ℝ) {m n : ℕ} (k : Fin (m + 2)) (l : Fin (m + 1))
    (H : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 2)) (Fin n)) (fun A => H (dropTwo k l A)) =
      prob (bernMat p (Fin m) (Fin n)) H := by
  unfold dropTwo
  rw [prob_dropRow p k (fun W => H (dropRow l W)), prob_dropRow p l H]

def TwoAtoms {m n : ℕ} (k : Fin (m + 2)) (l : Fin (m + 1))
    (Y : (Fin m → Fin n → Bool) → Fin n → ℝ)
    (A : Fin (m + 2) → Fin n → Bool) : Prop :=
  TailSmallBall.signSum (Y (dropTwo k l A)) ((dropRow k A) l) = 0 ∧
    TailSmallBall.signSum (Y (dropTwo k l A)) (A k) = 0

theorem prob_twoAtoms_and_le {p L t : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (k : Fin (m + 2)) (l : Fin (m + 1))
    (Y : (Fin m → Fin n → Bool) → Fin n → ℝ)
    (H : (Fin m → Fin n → Bool) → Prop)
    (hgood : ∀ W, H W → threshold p (Y W) L ≤ t) :
    prob (bernMat p (Fin (m + 2)) (Fin n))
        (fun A => H (dropTwo k l A) ∧ TwoAtoms k l Y A) ≤
      (L * t) ^ 2 * prob (bernMat p (Fin m) (Fin n)) H := by
  let H' : (Fin (m + 1) → Fin n → Bool) → Prop := fun W =>
    H (dropRow l W) ∧ TailSmallBall.signSum (Y (dropRow l W)) (W l) = 0
  have hfirst := prob_dropRow_and_le hp0 hp1 k H'
    (fun W v => TailSmallBall.signSum (Y (dropRow l W)) v = 0)
    (fun W hW => sign_atom_le_of_threshold_le hp0 hp1 hL _ (hgood _ hW.1) 0)
  have hsecond := prob_dropRow_and_le hp0 hp1 l H
    (fun W v => TailSmallBall.signSum (Y W) v = 0)
    (fun W hW => sign_atom_le_of_threshold_le hp0 hp1 hL _ (hgood W hW) 0)
  have hmul := mul_le_mul_of_nonneg_left hsecond (mul_nonneg (by linarith : 0 ≤ L) ht)
  have he : prob (bernMat p (Fin (m + 2)) (Fin n))
      (fun A => H (dropTwo k l A) ∧ TwoAtoms k l Y A) =
      prob (bernMat p (Fin (m + 2)) (Fin n))
        (fun A => H' (dropRow k A) ∧ TailSmallBall.signSum (Y (dropRow l (dropRow k A))) (A k) = 0) := by
    congr 1
    funext A
    simp only [H', dropTwo, TwoAtoms, and_assoc]
  rw [he]
  calc _ ≤ L * t * prob (bernMat p (Fin (m + 1)) (Fin n)) H' := hfirst
    _ ≤ L * t * (L * t * prob (bernMat p (Fin m) (Fin n)) H) := hmul
    _ = _ := by ring

/-- One exceptional event on the retained matrix, followed by the square of
the atom bound for the two independent rows. -/
theorem prob_twoAtoms_le {p L t : ℝ} {m n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (k : Fin (m + 2)) (l : Fin (m + 1))
    (Y : (Fin m → Fin n → Bool) → Fin n → ℝ)
    (H B : (Fin m → Fin n → Bool) → Prop)
    (hgood : ∀ W, H W → ¬ B W → threshold p (Y W) L ≤ t) :
    prob (bernMat p (Fin (m + 2)) (Fin n))
        (fun A => H (dropTwo k l A) ∧ TwoAtoms k l Y A) ≤
      prob (bernMat p (Fin m) (Fin n)) B +
        (L * t) ^ 2 * prob (bernMat p (Fin m) (Fin n)) H := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 2)) (Fin n)
  have hsub : ∀ A, (H (dropTwo k l A) ∧ TwoAtoms k l Y A) →
      B (dropTwo k l A) ∨
        (H (dropTwo k l A) ∧ ¬ B (dropTwo k l A)) ∧ TwoAtoms k l Y A := by
    intro A hA
    by_cases hB : B (dropTwo k l A)
    · exact Or.inl hB
    · exact Or.inr ⟨⟨hA.1, hB⟩, hA.2⟩
  have hu := (prob_mono hlaw.nonneg hsub).trans (prob_or_le hlaw.nonneg _ _)
  rw [prob_dropTwo] at hu
  have hcond := prob_twoAtoms_and_le hp0 hp1 hL ht k l Y (fun W => H W ∧ ¬ B W)
    (fun W hW => hgood W hW.1 hW.2)
  have hmono := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
    (fun W (h : H W ∧ ¬ B W) => h.1)
  have hm := mul_le_mul_of_nonneg_left hmono (sq_nonneg (L * t))
  linarith

end

end NearFair
