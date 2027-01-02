module

public import Review.ExpansionLinkProof.SquaresAlgebra
public import Review.ExpansionLinkProof.RankTotals
public import Review.ExpansionProof.LinkBorder

@[expose] public section

/-! # The counts of matrices behind the formulas -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSquares

open Finset
open scoped Classical Matrix
open FiniteMath.Boundary.Links

variable {m n r : ℕ}

theorem signs_eq (m n r : ℕ) : signs m n r = ExpansionLinkRank.ranked m n r := by
  simp only [signs, ExpansionLinkRank.ranked, ExpansionLinkRank.count, and_true]
  rfl

theorem array_false (x : Fin m → Fin n → Bool) :
    array false x = Matrix.of fun i j => if x i j then (1:ℝ) else -1 := by
  ext i j
  simp [array]

theorem array_true (x : Fin m → Fin n → Bool) :
    array true x = Matrix.of fun i j => if x i j then (1:ℝ) else 0 := by
  ext i j
  simp [array]

theorem border (m n r : ℕ) : signs (m+1) (n+1) (r+1) = 2^(m+n+1) * bits m n r := by
  have h := Border.count (m := m) (n := n) (fun x => (array true x).rank = r)
    (fun x => (array false x).rank = r+1) fun x => by rw [Border.rank_sign]; omega
  simp only [array_false, array_true] at h
  rw [mul_comm]
  exact h

theorem remove (A : Matrix (Fin (m+1)) (Fin (n+1)) ℝ) (hr : ∀ j, A 0 j = 1) (hc : ∀ i, A i 0 = 1) :
    A.rank = (Matrix.of fun (i : Fin m) (j : Fin n) => (1 - A i.succ j.succ)/2).rank + 1 := by
  rw [← Border.rank_framed]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Border.framed, hr]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Border.framed, hc]
    · simp [Border.framed]
      ring

theorem bits_zero (h : n < r) : bits n n r = 0 := by
  unfold bits
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  have := (Matrix.rank_le_height (Matrix.of fun i j => if x i j then (1:ℝ) else 0)).trans_lt h
  omega

theorem W_blocks (a t : ℕ) : W a t = (ExpansionLinkRank.blocks t a : ℤ) := by
  unfold W ExpansionLinkRank.blocks
  split
  · push_cast
    rfl
  · rfl

/-- The expression of the paper is the count when Q is. -/
theorem low_eq {d : ℕ} (hd : d ≤ 3) {Q : ℕ → ℤ} (hQ : ∀ n, d ≤ n → (signs d n d : ℤ) = Q n)
    (hm : d ≤ m) (hn : d ≤ n) : (signs m n d : ℤ) = low d Q m n := by
  have h := ExpansionLinkRank.low_total m n d hm hn hd
  simp only [← signs_eq] at h
  have h : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h
  push_cast at h
  rw [hQ n hn, hQ m hm, hQ d le_rfl] at h
  unfold low
  rw [W_blocks, W_blocks]
  linarith

theorem full₁ (hn : 1 ≤ n) : (signs 1 n 1 : ℤ) = Q₁ n := by
  have h := ExpansionLinkRank.full_split 1 n le_rfl hn
  rw [Ico_self, sum_empty, add_zero, one_mul, ← signs_eq] at h
  rw [h]
  push_cast
  rfl

theorem full₂ (hn : 2 ≤ n) : (signs 2 n 2 : ℤ) = Q₂ n := by
  have h := ExpansionLinkRank.full_split 2 n (by decide) hn
  simp only [← signs_eq, sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  have h : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h
  push_cast at h
  rw [low_eq (by decide) (fun _ => full₁) (by decide) (by omega : 1 ≤ n)] at h
  unfold Q₂
  linarith

theorem full₃ (hn : 3 ≤ n) : (signs 3 n 3 : ℤ) = Q₃ n := by
  have h := ExpansionLinkRank.full_split 3 n (by decide) hn
  simp only [← signs_eq, sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1),
    Ico_self, sum_empty, zero_add] at h
  have h : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h
  push_cast at h
  rw [low_eq (by decide) (fun _ => full₁) (by decide) (by omega : 1 ≤ n),
    low_eq (by decide) (fun _ => full₂) (by decide) (by omega : 2 ≤ n)] at h
  unfold Q₃
  linarith

theorem full₄ (hn : 4 ≤ n) : (signs 4 n 4 : ℤ) = Q₄ n := by
  have h := ExpansionLinkRank.full_split 4 n (by decide) hn
  simp only [← signs_eq, sum_Ico_succ_top (by decide : 1 ≤ 3), sum_Ico_succ_top (by decide : 1 ≤ 2),
    sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  have h : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h
  push_cast at h
  rw [low_eq (by decide) (fun _ => full₁) (by decide) (by omega : 1 ≤ n),
    low_eq (by decide) (fun _ => full₂) (by decide) (by omega : 2 ≤ n),
    low_eq (by decide) (fun _ => full₃) (by decide) (by omega : 3 ≤ n)] at h
  unfold Q₄
  linarith

theorem count_three (hm : 3 ≤ m) (hn : 3 ≤ n) : (signs m n 3 : ℤ) = rankThree m n :=
  low_eq le_rfl (fun _ => full₃) hm hn

theorem count_four (hm : 4 ≤ m) (hn : 4 ≤ n) : (signs m n 4 : ℤ) = rankFour m n := by
  have h := ExpansionLinkRank.four_total m n hm hn
  simp only [← signs_eq, Fiber.fourth, ← ExpansionLinkRank.blocks_eq] at h
  have h : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h
  push_cast at h
  rw [full₄ hn, full₄ hm, full₄ le_rfl] at h
  simp only [← W_blocks] at h
  unfold rankFour low
  linarith

theorem bits_two (n : ℕ) : (bits n n 2 : ℚ) = A401073 n := by
  have h := three_agree n
  obtain hn | hn | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · subst hn
    rw [bits_zero (by decide), small_zero.1, Nat.cast_zero]
  · subst hn
    rw [bits_zero (by decide), small_zero.2.1, Nat.cast_zero]
  rw [← count_three (by omega) (by omega), border] at h
  push_cast at h
  rw [show n+n+1 = 2*n+1 by ring] at h
  exact mul_left_cancel₀ (by positivity) h

theorem bits_three (n : ℕ) : (bits n n 3 : ℚ) = A401074 n := by
  have h := four_agree n
  obtain hn | hn | hn | hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · subst hn
    rw [bits_zero (by decide), small_zero.2.2.1, Nat.cast_zero]
  · subst hn
    rw [bits_zero (by decide), small_zero.2.2.2.1, Nat.cast_zero]
  · subst hn
    rw [bits_zero (by decide), small_zero.2.2.2.2, Nat.cast_zero]
  rw [← count_four (by omega) (by omega), border] at h
  push_cast at h
  rw [show n+n+1 = 2*n+1 by ring] at h
  exact mul_left_cancel₀ (by positivity) h

theorem list_two : (List.range 21).map (fun n => bits n n 2) = terms73 := by
  apply List.map_injective_iff.mpr (Nat.cast_injective (R := ℚ))
  rw [← values_two, List.map_map]
  exact List.map_congr_left fun n _ => bits_two n

theorem list_three : (List.range 18).map (fun n => bits n n 3) = terms74 := by
  apply List.map_injective_iff.mpr (Nat.cast_injective (R := ℚ))
  rw [← values_three, List.map_map]
  exact List.map_congr_left fun n _ => bits_three n

end FiniteMath.Verification.ExpansionLinkSquares
end
