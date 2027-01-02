module

public import Review.ExpansionLinkProof.RankValues

@[expose] public section

/-! # Values at ranks three and four, and the three exact totals -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Finset

attribute [local irreducible] ranked


theorem v11 : ranked 1 1 1 = 2 := by
  simpa using full_split 1 1 (by decide) (by decide)

private theorem v12 : ranked 1 2 1 = 4 := by
  simpa using full_split 1 2 (by decide) (by decide)

private theorem v13 : ranked 1 3 1 = 8 := by
  simpa using full_split 1 3 (by decide) (by decide)

private theorem v14 : ranked 1 4 1 = 16 := by
  simpa using full_split 1 4 (by decide) (by decide)

private theorem v15 : ranked 1 5 1 = 32 := by
  simpa using full_split 1 5 (by decide) (by decide)

private theorem v16 : ranked 1 6 1 = 64 := by
  simpa using full_split 1 6 (by decide) (by decide)

theorem v22 : ranked 2 2 2 = 8 := q2.1

private theorem v23 : ranked 2 3 2 = 48 := q2.2.1

theorem v24 : ranked 2 4 2 = 224 := q2.2.2.1

private theorem v25 : ranked 2 5 2 = 960 := q2.2.2.2.1

private theorem v26 : ranked 2 6 2 = 3968 := q2.2.2.2.2

private theorem t331 : ranked 3 3 1 = 32 := by
  have h := low_total 3 3 1 (by decide) (by decide) (by decide)
  rw [b 3 1 4 (by decide)] at h
  rw [v11, v13] at h
  norm_num at h
  omega

private theorem t332 : ranked 3 3 2 = 288 := by
  have h := low_total 3 3 2 (by decide) (by decide) (by decide)
  rw [b 3 2 6 (by decide)] at h
  rw [v22, v23] at h
  norm_num at h
  omega

theorem v33 : ranked 3 3 3 = 192 := by
  have h := full_split 3 3 (by decide) (by decide)
  simp only [sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  rw [t331, t332] at h
  norm_num at h
  omega

private theorem t341 : ranked 3 4 1 = 64 := by
  have h := low_total 3 4 1 (by decide) (by decide) (by decide)
  rw [b 3 1 4 (by decide), b 4 1 8 (by decide)] at h
  rw [v11, v13, v14] at h
  norm_num at h
  omega

private theorem t342 : ranked 3 4 2 = 1344 := by
  have h := low_total 3 4 2 (by decide) (by decide) (by decide)
  rw [b 3 2 6 (by decide), b 4 2 28 (by decide)] at h
  rw [v22, v23, v24] at h
  norm_num at h
  omega

theorem v34 : ranked 3 4 3 = 2688 := by
  have h := full_split 3 4 (by decide) (by decide)
  simp only [sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  rw [t341, t342] at h
  norm_num at h
  omega

private theorem t351 : ranked 3 5 1 = 128 := by
  have h := low_total 3 5 1 (by decide) (by decide) (by decide)
  rw [b 3 1 4 (by decide), b 5 1 16 (by decide)] at h
  rw [v11, v13, v15] at h
  norm_num at h
  omega

private theorem t352 : ranked 3 5 2 = 5760 := by
  have h := low_total 3 5 2 (by decide) (by decide) (by decide)
  rw [b 3 2 6 (by decide), b 5 2 120 (by decide)] at h
  rw [v22, v23, v25] at h
  norm_num at h
  omega

theorem v35 : ranked 3 5 3 = 26880 := by
  have h := full_split 3 5 (by decide) (by decide)
  simp only [sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  rw [t351, t352] at h
  norm_num at h
  omega

private theorem t361 : ranked 3 6 1 = 256 := by
  have h := low_total 3 6 1 (by decide) (by decide) (by decide)
  rw [b 3 1 4 (by decide), b 6 1 32 (by decide)] at h
  rw [v11, v13, v16] at h
  norm_num at h
  omega

private theorem t362 : ranked 3 6 2 = 23808 := by
  have h := low_total 3 6 2 (by decide) (by decide) (by decide)
  rw [b 3 2 6 (by decide), b 6 2 496 (by decide)] at h
  rw [v22, v23, v26] at h
  norm_num at h
  omega

theorem v36 : ranked 3 6 3 = 238080 := by
  have h := full_split 3 6 (by decide) (by decide)
  simp only [sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  rw [t361, t362] at h
  norm_num at h
  omega

theorem t441 : ranked 4 4 1 = 128 := by
  have h := low_total 4 4 1 (by decide) (by decide) (by decide)
  rw [b 4 1 8 (by decide)] at h
  rw [v11, v14] at h
  norm_num at h
  omega

theorem t442 : ranked 4 4 2 = 6272 := by
  have h := low_total 4 4 2 (by decide) (by decide) (by decide)
  rw [b 4 2 28 (by decide)] at h
  rw [v22, v24] at h
  norm_num at h
  omega

private theorem t443 : ranked 4 4 3 = 36864 := by
  have h := low_total 4 4 3 (by decide) (by decide) (by decide)
  rw [b 4 3 12 (by decide)] at h
  rw [v33, v34] at h
  norm_num at h
  omega

theorem v44 : ranked 4 4 4 = 22272 := by
  have h := full_split 4 4 (by decide) (by decide)
  simp only [sum_Ico_succ_top (by decide : 1 ≤ 3), sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  rw [t441, t442, t443] at h
  norm_num at h
  omega

private theorem t461 : ranked 4 6 1 = 512 := by
  have h := low_total 4 6 1 (by decide) (by decide) (by decide)
  rw [b 4 1 8 (by decide), b 6 1 32 (by decide)] at h
  rw [v11, v14, v16] at h
  norm_num at h
  omega

private theorem t462 : ranked 4 6 2 = 111104 := by
  have h := low_total 4 6 2 (by decide) (by decide) (by decide)
  rw [b 4 2 28 (by decide), b 6 2 496 (by decide)] at h
  rw [v22, v24, v26] at h
  norm_num at h
  omega

private theorem t463 : ranked 4 6 3 = 3133440 := by
  have h := low_total 4 6 3 (by decide) (by decide) (by decide)
  rw [b 4 3 12 (by decide), b 6 3 720 (by decide)] at h
  rw [v33, v34, v36] at h
  norm_num at h
  omega

theorem v46 : ranked 4 6 4 = 13532160 := by
  have h := full_split 4 6 (by decide) (by decide)
  simp only [sum_Ico_succ_top (by decide : 1 ≤ 3), sum_Ico_succ_top (by decide : 1 ≤ 2), sum_Ico_succ_top (by decide : 1 ≤ 1), Ico_self, sum_empty, zero_add] at h
  rw [t461, t462, t463] at h
  norm_num at h
  omega

theorem t553 : ranked 5 5 3 = 3456000 := by
  have h := low_total 5 5 3 (by decide) (by decide) (by decide)
  rw [b 5 3 100 (by decide)] at h
  rw [v33, v35] at h
  norm_num at h
  omega

theorem t664 : ranked 6 6 4 = 6471168000 := by
  have h := four_total 6 6 (by decide) (by decide)
  have hf : Boundary.Links.Fiber.fourth 6 6 = 940032000 := by decide
  rw [b 6 4 260 (by decide), hf, v44, v46] at h
  norm_num at h
  omega

end FiniteMath.Verification.ExpansionLinkRank
end
