module

public import Review.ExpansionLinkProof.RankTotals

@[expose] public section

/-! # One side, both sides or neither at exact deficiency two -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Finset Module
open scoped Classical Matrix
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.Links

variable {m d : ℕ}

theorem one_side_iff (A : Board m m) :
    OneSide A ↔ Fiber.uniqueHit 2 (Partition.family m 2) (Fiber.columns m m 2) A := by
  rw [OneSide, witness_iff, witness_iff, Fiber.uniqueHit, Fiber.columns, ite_eq_left rfl]

theorem per_eq (hd : d + 2 = m) :
    Fiber.perWitness m m d 2 = ranked d m d - blocks m d * ranked d d d := by
  rw [Fiber.perWitness, Fiber.columns, ite_eq_left rfl, blocks_card hd, ranked_full, ranked_full]

theorem one_side_count (hd : d + 2 = m) :
    count m m d OneSide = (blocks m d + blocks m d) * (ranked d m d - blocks m d * ranked d d d) := by
  rw [show @OneSide m = Fiber.uniqueHit 2 (Partition.family m 2) (Fiber.columns m m 2) from
    funext fun A => propext (one_side_iff A), count_eq,
    Fiber.count_single hd (Subset.refl _) (Subset.refl _), per_eq hd, Fiber.columns,
    ite_eq_left rfl, blocks_card hd]

theorem both_count (hd : d + 2 = m) :
    count m m d Both = blocks m d * blocks m d * ranked d d d := by
  have h : @Both m = fun A => Fiber.hits (Partition.family m 2) A ∧
      Fiber.hits (Partition.family m 2) Aᵀ := by
    funext A
    rw [Both, witness_iff, witness_iff]
  rw [h, count_eq, Fiber.both_count hd hd (Subset.refl _) (Subset.refl _), blocks_card hd, ranked_full]

theorem three_parts (m d : ℕ) :
    count m m d OneSide + count m m d Both + count m m d Neither = ranked m m d := by
  simp only [ranked, count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold OneSide Both Neither
  by_cases hr : (board x).rank = d <;> by_cases h₁ : Witness 2 (board x) <;>
    by_cases h₂ : Witness 2 (board x)ᵀ <;> simp [hr, h₁, h₂]

theorem row_only (hd : d + 2 = m) {V : Space m} (hV : Maximal 2 V) :
    count m m d (fun A => Fits V A ∧ ¬ Witness 2 Aᵀ) =
      ranked d m d - blocks m d * ranked d d d := by
  have h : (fun A : Board m m => Fits V A ∧ ¬ Witness 2 Aᵀ) = Fiber.uniqueHit 2 {V} ∅ := by
    funext A
    rw [witness_iff, Fiber.uniqueHit, Fiber.columns, ite_eq_left rfl]
    simp [Fiber.hits]
    exact fun _ => Iff.rfl
  rw [h, count_eq, Fiber.count_single hd (singleton_subset_iff.mpr (maximal_iff.mp hV))
    (empty_subset _), per_eq hd, card_singleton, card_empty, add_zero, one_mul]

theorem column_only (hd : d + 2 = m) {V : Space m} (hV : Maximal 2 V) :
    count m m d (fun A => Fits V Aᵀ ∧ ¬ Witness 2 A) =
      ranked d m d - blocks m d * ranked d d d := by
  have h : (fun A : Board m m => Fits V Aᵀ ∧ ¬ Witness 2 A) = Fiber.uniqueHit 2 ∅ {V} := by
    funext A
    rw [witness_iff, Fiber.uniqueHit, Fiber.columns, ite_eq_left rfl]
    simp [Fiber.hits]
    exact fun _ => Iff.rfl
  have hc : ({V} : Finset (Space m)) ⊆ Fiber.columns m m 2 := by
    rw [Fiber.columns, ite_eq_left rfl]
    exact singleton_subset_iff.mpr (maximal_iff.mp hV)
  rw [h, count_eq, Fiber.count_single hd (empty_subset _) hc, per_eq hd, card_singleton,
    card_empty, zero_add, one_mul]

end FiniteMath.Verification.ExpansionLinkRank
end
