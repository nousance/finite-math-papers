module

public import Review.ExpansionProof.LinkRankCover
public import Review.ExpansionProof.LinkRankCompress
public import Review.ExpansionProof.LinkRankShapeBoard
public import Review.ExpansionProof.LinkRankFive
public import Review.ExpansionProof.LinkRankDistinct
public import Review.ExpansionProof.LinkRankWallGeo
public import Review.ExpansionProof.LinkRankToWall
public import Review.ExpansionProof.LinkRankWallCard

/-! # The first rank at which signed partitions do not exhaust the count -/

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Module Finset Expansion
open scoped Classical Matrix

variable {m n d k l : ℕ} {A : Board m n}

/-- Normalize each four-term relation so its first nonzero sign is positive. -/
theorem facets_eq : facets = codes.image wall := by
  ext V
  rw [mem_image]
  refine ⟨facet_wall, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact wall_facet hz (wall_size hz)

theorem facets_card : facets.card = 40 := by
  rw [facets_eq, card_image_of_injOn wall_inj, codes_card]

/-- Once a wall is fixed, every choice of at least five different
projective column types spans it. This counts labelled rows and columns. -/
theorem reduced_five (b : ℕ) (hb : 5 ≤ b) :
    sector 5 b 4 5 b = 40 * (2^b * Nat.descFactorial 6 b) := by
  rw [five_sum b hb]
  have hw (V : Core.Space 5) (hv : V ∈ facets) :
      distinctCount V b = 2^b * Nat.descFactorial 6 b := by
    obtain ⟨z, hz, rfl⟩ := facet_wall hv
    exact distinct_count _ _ (wall_size hz)
  rw [sum_congr rfl hw, sum_const, smul_eq_mul, facets_card]

/-- All exceptions to the rank-four copy count lie in these three sectors. -/
theorem outside_four (m n : ℕ) : outside m n 4 =
    sector m n 4 5 5 + sector m n 4 5 6 + sector m n 4 6 5 := by
  simp only [outside, sector, count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hr : (signMatrix x).rank = 4
  · have h := rank_four_shapes x hr
    simp only [hr, true_and]
    split_ifs <;> omega
  · simp [hr]

/-- Each exceptional core receives independent signed repetitions along
both axes. The coefficients distinguish the two rectangular orientations. -/
def fourth (m n : ℕ) : ℕ :=
  921600 * (blocks m 5 * blocks n 5 +
    2 * blocks m 5 * blocks n 6 + 2 * blocks m 6 * blocks n 5)

theorem fourth_count (m n : ℕ) : outside m n 4 = fourth m n := by
  have h55 : sector 5 5 4 5 5 = 921600 :=
    (reduced_five 5 le_rfl).trans (by decide)
  have h56 : sector 5 6 4 5 6 = 1843200 :=
    (reduced_five 6 (by decide)).trans (by decide)
  rw [outside_four, compress m n 4 5 5 (by decide), compress m n 4 5 6 (by decide),
    compress m n 4 6 5 (by decide), sector_transpose 6 5 4 6 5, h55, h56, fourth]
  ring

/-- Exact rank-four count on every rectangle with both dimensions at least four. -/
theorem rank_four_count (hm : 4 ≤ m) (hn : 4 ≤ n) :
    count m n 4 (fun _ => True) + blocks m 4 * blocks n 4 * fullCount 4 4 =
      blocks m 4 * fullCount 4 n + blocks n 4 * fullCount 4 m + fourth m n := by
  rw [← fourth_count]
  exact with_outside (Nat.add_sub_of_le hm) (Nat.add_sub_of_le hn)

end FiniteMath.Boundary.Links.Fiber
end
