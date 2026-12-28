module

public import Review.BinaryProductProof.Hierarchy
import all Review.BinaryProductProof.BasicMatrix

/-! # The last possible sizes above 25 at binary real rank seven

The level-three product bound leaves 27 by 27 and 28 by 27 after
bordering and completion. At the second projection we can use a second
level-two bound in width one. This avoids any parity assumption on the
fibres or any requirement that the original rows be complete.
-/

noncomputable section
namespace SignProjection.Small

open Hierarchy

private lemma cannot_cut (D : Cut) (ab : 27 ≤ D.S.a) (bb : D.S.b = 27)
    (rank : D.S.rank ≤ 8) (sat : D.S.Saturated) : False := by
  have a := D.a_eq
  have b := D.b_eq
  have c := D.c_eq
  have ordered := D.a_le
  have hc : 14 ≤ D.c := by omega
  have ha : 14 ≤ D.a₀ := by omega
  have drop : D.agree.rank < D.S.rank := D.minimal.drop
  have high : 7 ≤ D.agree.rank := by
    by_contra! h
    have tiny : 2 * (D.a₀ * D.c) ≤ 6 * 2^6 := D.agree.zero_bound (by omega)
    have lower := Nat.mul_le_mul ha hc
    omega
  have r7 : D.agree.rank = 7 := by omega
  have cap : D.a₀ * D.c ≤ 360 :=
    all_levels 5 2 (by decide) D.agree (by omega)
      (show 24 < 2*D.a₀ by omega) (show 24 < 2*D.c by omega)
  have many : 2 ≤ D.x := by
    by_contra! few
    have := Nat.mul_le_mul ha (show 26 ≤ D.c by omega)
    omega
  obtain ⟨F⟩ := D.frame_exists (by omega) sat
  have ratio := F.ratio many
  have gap := F.enough
  have rank' := F.rank_eq
  have rows := F.first_cap
  have removed := F.second_cap
  have width : 2 * D.x ≤ 2 ^ D.pairs.rank := D.pairs.a_bound
  rw [D.p_eq] at width
  have big : 18 ≤ D.a₀ := by omega
  have short : D.a₀ ≤ 25 := by
    by_contra! h
    have := Nat.mul_le_mul (show 26 ≤ D.a₀ by omega) hc
    omega
  have small : F.w ≤ 3 := by
    by_contra! h
    have := width.trans (Nat.pow_le_pow_right (by decide) (show D.p ≤ 3 by omega))
    have := Nat.mul_le_mul big (show 23 ≤ D.c by omega)
    omega
  have positive : 1 ≤ F.w := by
    by_contra! h
    rw [show F.w = 0 by omega] at removed
    omega
  have cases : F.w = 1 ∨ F.w = 2 ∨ F.w = 3 := by omega
  rcases cases with hw|hw|hw
  · rw [hw] at rows removed
    have enough : 13 ≤ D.M := by omega
    have x : 13 ≤ D.x := by
      by_contra! h
      have := Nat.mul_le_mul (show 25 ≤ D.a₀ by omega) (show 15 ≤ D.c by omega)
      omega
    have tiny : D.x * D.M ≤ 160 :=
      all_levels 4 2 (by decide) D.pairs (by rw [D.p_eq]; omega)
        (show 20 < 2*D.x by omega) (show 20 < 2*D.M by omega)
    have := Nat.mul_le_mul x enough
    omega
  · rw [hw] at rows removed
    have x : D.x = 12 := by
      by_contra! h
      have := Nat.mul_le_mul (show 23 ≤ D.a₀ by omega) (show 16 ≤ D.c by omega)
      omega
    have tiny : 2*(D.x * D.M) ≤ 5 * 2^5 :=
      D.pairs.zero_bound (by rw [D.p_eq]; omega)
    rw [x] at tiny
    have loss := F.fibre_loss (by omega) (by omega)
    rw [hw] at loss
    omega
  · rw [hw] at removed
    rw [show D.p = 4 by omega] at width
    have := Nat.mul_le_mul (show 19 ≤ D.a₀ by omega) (show 19 ≤ D.c by omega)
    omega

private lemma no_large_system (S : System) (rank : S.rank ≤ 8)
    (a : 27 ≤ S.a) (b : 27 ≤ S.b) : False := by
  obtain ⟨T,le,least,order,_,sat⟩ := S.improve
  have side : 27 ≤ T.b := (le_min a b).trans least
  have cap : T.a * T.b ≤ 760 :=
    all_levels 5 3 (by decide) T (le.trans rank)
      (show 48 < 2*T.a by omega) (show 48 < 2*T.b by omega)
  have width : T.b = 27 := by
    by_contra! h
    have := Nat.mul_le_mul (show 28 ≤ T.a by omega) (show 28 ≤ T.b by omega)
    omega
  obtain ⟨D,rfl⟩ := T.has_cut (by omega)
  exact cannot_cut D (by omega) width (le.trans rank) sat

open Model

/-- Every basic zero-one matrix of real rank at most seven has a side of size at most 25. -/
public theorem seven {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nzRow : ∀ i, M.row i ≠ 0) (nzCol : ∀ j, M.col j ≠ 0)
    (rank : M.rank ≤ 7) : min (Fintype.card I) (Fintype.card J) ≤ 25 := by
  have signed : ∀ i j, IsSign (bordered M i j) := by
    rintro (_ | i) (_ | j)
    · left; norm_num [bordered]
    · left; norm_num [bordered]
    · left; norm_num [bordered]
    · rcases binary i j with h | h <;> norm_num [bordered, IsSign, h]
  have reduced : Reduced (bordered M).col := by
    have tr : (bordered M).transpose = bordered M.transpose := by
      ext i j
      cases i <;> cases j <;> rfl
    change Reduced (bordered M).transpose.row
    rw [tr]
    exact bordered_rows M.transpose cols nzCol
  obtain ⟨S,a,b,r⟩ := realize (bordered M) signed (bordered_rows M rows nzRow) reduced
  rw [Fintype.card_option] at a b
  have le := bordered_rank M
  by_contra! h
  exact no_large_system S (by omega) (by omega) (by omega)

end SignProjection.Small
