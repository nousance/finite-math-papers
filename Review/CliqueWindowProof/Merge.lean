module

public import Review.CliqueTopologyProof.Side

@[expose] public section

/-! # Further points from two frames

The points of a second frame can be put on one side of a first frame, nearer than all its points of
this side. Then the numbers of antichains that meet the further points add up. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {C X Y : Type}

namespace Frame

/-- All further points lie on the positive side. -/
def Up (F : Frame C X) : Prop := ∀ x, 0 < F.level x

/-- A frame that contains the points of two frames, with different levels. -/
theorem meeting_add [Fintype C] [Fintype X] [Fintype Y] (F : Frame C X) (G : Frame C Y)
    (F' : Frame C (X ⊕ Y))
    (left : ∀ x x', F'.level (.inl x) = F'.level (.inl x') ↔ F.level x = F.level x')
    (right : ∀ y y', F'.level (.inr y) = F'.level (.inr y') ↔ G.level y = G.level y')
    (apart : ∀ x y, F'.level (.inl x) ≠ F'.level (.inr y))
    (seesl : ∀ x, F'.sees (.inl x) = F.sees x) (seesr : ∀ y, F'.sees (.inr y) = G.sees y) :
    F'.meeting = F.meeting + G.meeting := by
  have h := F'.parts_sum ((univ.image F.same).disjSum (univ.image G.same))
    (Sum.elim (fun R => R.map Function.Embedding.inl) fun R => R.map Function.Embedding.inr) ?_ ?_
  · rw [meeting_eq F', ← h, sum_disjSum]
    unfold meeting
    congr 1
    · refine sum_congr rfl fun R _ => ?_
      simp only [Sum.elim_inl]
      rw [part_map]
      refine sum_congr rfl fun S _ => ?_
      congr 2
      ext c
      simp [seesl, common]
    · refine sum_congr rfl fun R _ => ?_
      simp only [Sum.elim_inr]
      rw [part_map]
      refine sum_congr rfl fun S _ => ?_
      congr 2
      ext c
      simp [seesr, common]
  · rintro (R | R) hi (R' | R') hj z hz hz'
    · obtain ⟨y, -, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hi)
      obtain ⟨w, -, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hj)
      simp only [Sum.elim_inl, mem_map] at hz hz'
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨x', hx', e⟩ := hz'
      obtain rfl : x' = x := Sum.inl.inj e
      congr 1
      ext v
      rw [mem_same, mem_same, ← F.mem_same.mp hx, F.mem_same.mp hx']
    · simp only [Sum.elim_inl, Sum.elim_inr, mem_map] at hz hz'
      obtain ⟨x, -, rfl⟩ := hz
      obtain ⟨x', -, e⟩ := hz'
      exact absurd e Sum.inr_ne_inl
    · simp only [Sum.elim_inl, Sum.elim_inr, mem_map] at hz hz'
      obtain ⟨x, -, rfl⟩ := hz
      obtain ⟨x', -, e⟩ := hz'
      exact absurd e Sum.inl_ne_inr
    · obtain ⟨y, -, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hi)
      obtain ⟨w, -, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hj)
      simp only [Sum.elim_inr, mem_map] at hz hz'
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨x', hx', e⟩ := hz'
      obtain rfl : x' = x := Sum.inr.inj e
      congr 1
      ext v
      rw [mem_same, mem_same, ← G.mem_same.mp hx, G.mem_same.mp hx']
  · rintro S ⟨z, hz⟩
    constructor
    · intro hS
      rcases z with x | y
      · refine ⟨.inl (F.same x), inl_mem_disjSum.mpr (mem_image_of_mem _ (mem_univ x)), ?_⟩
        rintro (x' | y) hw
        · exact mem_map.mpr ⟨x', F.mem_same.mpr ((left _ _).mp (hS _ hw _ hz)), rfl⟩
        · exact absurd (hS _ hz _ hw) (apart x y)
      · refine ⟨.inr (G.same y), inr_mem_disjSum.mpr (mem_image_of_mem _ (mem_univ y)), ?_⟩
        rintro (x | y') hw
        · exact absurd (hS _ hw _ hz) (apart x y)
        · exact mem_map.mpr ⟨y', G.mem_same.mpr ((right _ _).mp (hS _ hw _ hz)), rfl⟩
    · rintro ⟨R | R, hi, hS⟩ w hw w' hw'
      · obtain ⟨y, -, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hi)
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (hS hw)
        obtain ⟨x', hx', rfl⟩ := mem_map.mp (hS hw')
        exact (left _ _).mpr ((F.mem_same.mp hx).trans (F.mem_same.mp hx').symm)
      · obtain ⟨y, -, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hi)
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (hS hw)
        obtain ⟨x', hx', rfl⟩ := mem_map.mp (hS hw')
        exact (right _ _).mpr ((G.mem_same.mp hx).trans (G.mem_same.mp hx').symm)

theorem merge [Fintype C] [Fintype X] [Fintype Y] (F : Frame C X) (side : Prop) (G : Frame C Y)
    (up : G.Up) (low : ∀ x, (0 < F.level x ↔ side) → ∀ y, F.sees x ⊆ G.sees y) :
    ∃ F' : Frame C (X ⊕ Y),
      (∀ x, F'.level (.inl x) = F.level x ∧ F'.sees (.inl x) = F.sees x) ∧
      (∀ y, (0 < F'.level (.inr y) ↔ side) ∧ F'.sees (.inr y) = G.sees y) ∧
      F'.meeting = F.meeting + G.meeting := by
  obtain ⟨ε, hε, near⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ |F.level x| := by
    rcases isEmpty_or_nonempty X with h | h
    · exact ⟨1, one_pos, fun x => h.elim x⟩
    · obtain ⟨x, -, hx⟩ := exists_min_image univ (fun x => |F.level x|) univ_nonempty
      exact ⟨_, abs_pos.mpr (F.level_ne x), fun y => hx y (mem_univ y)⟩
  obtain ⟨M, hM, far⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y, G.level y < M := by
    rcases isEmpty_or_nonempty Y with h | h
    · exact ⟨1, one_pos, fun x => h.elim x⟩
    · obtain ⟨y, -, hy⟩ := exists_max_image univ (fun y => G.level y) univ_nonempty
      exact ⟨G.level y + 1, by have := up y; linarith, fun z => by
        have := hy z (mem_univ z)
        linarith⟩
  have hεM : 0 < ε / M := div_pos hε hM
  let level : Y → ℝ := fun y => (if side then 1 else -1) * (ε / M * G.level y)
  have size (y) : |level y| = ε / M * G.level y := by
    simp only [level]
    rw [abs_mul, abs_of_pos (mul_pos hεM (up y))]
    split <;> simp
  have less (y) : ε / M * G.level y < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
    exact mul_lt_mul_of_pos_left (far y) hε
  have onside (y) : 0 < level y ↔ side := by
    have := mul_pos hεM (up y)
    simp only [level]
    split
    · rename_i hs
      simpa [hs] using this
    · rename_i hs
      simp only [hs, iff_false, not_lt]
      linarith
  let F' : Frame C (X ⊕ Y) :=
    { level := Sum.elim F.level level
      sees := Sum.elim F.sees G.sees
      level_ne := by
        rintro (x | y)
        · exact F.level_ne x
        · exact abs_pos.mp ((size y).symm ▸ mul_pos hεM (up y))
      nested := by
        rintro (x | y) (x' | y') hs h
        · exact F.nested x x' hs h
        · simp only [Sum.elim_inl, Sum.elim_inr, size] at h
          exact absurd (near x) (not_le.mpr (h.trans (less y')))
        · simp only [Sum.elim_inl, Sum.elim_inr] at hs ⊢
          exact low x' (hs.symm.trans (onside y)) y
        · simp only [Sum.elim_inr, size] at h ⊢
          refine G.nested y y' ⟨fun _ => up y', fun _ => up y⟩ ?_
          rw [abs_of_pos (up y), abs_of_pos (up y')]
          exact lt_of_mul_lt_mul_left h hεM.le }
  refine ⟨F', fun x => ⟨rfl, rfl⟩, fun y => ⟨onside y, rfl⟩, ?_⟩
  refine meeting_add F G F' (fun _ _ => Iff.rfl) ?_ ?_ (fun _ => rfl) fun _ => rfl
  · intro y y'
    change level y = level y' ↔ _
    constructor
    · intro h
      have h' := congrArg abs h
      rw [size, size] at h'
      exact mul_left_cancel₀ hεM.ne' h'
    · intro h
      simp only [level, h]
  · intro x y h
    have h' : |F.level x| = |level y| := congrArg _ h
    rw [size] at h'
    exact absurd (near x) (not_le.mpr (h' ▸ less y))

/-- All further points have the same level. -/
theorem meeting_one [Fintype C] [Fintype X] (F : Frame C X) (h : ∀ x y, F.level x = F.level y) :
    F.meeting = F.part univ := by
  rw [meeting_eq, part]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_univ]
  exact ⟨fun h => h.2, fun hS => ⟨fun x _ y _ => h x y, hS⟩⟩

/-- Another name for the further points. -/
theorem rename [Fintype C] [Fintype X] [Fintype Y] (F : Frame C X) (e : Y ≃ X) :
    ∃ G : Frame C Y, (∀ y, G.level y = F.level (e y) ∧ G.sees y = F.sees (e y)) ∧
      G.meeting = F.meeting := by
  let G : Frame C Y :=
    { level := F.level ∘ e
      sees := F.sees ∘ e
      level_ne := fun y => F.level_ne _
      nested := fun y y' => F.nested _ _ }
  refine ⟨G, fun y => ⟨rfl, rfl⟩, ?_⟩
  rw [meeting_eq, meeting_eq]
  refine sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨-, flat, hne⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨mem_univ _, ?_, hne.map⟩
    intro x hx x' hx'
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hx'
    exact flat y hy y' hy'
  · intro S _ S' _ h
    exact map_injective _ h
  · intro S hS
    obtain ⟨-, flat, hne⟩ := mem_filter.mp hS
    refine ⟨S.map e.symm.toEmbedding, mem_filter.mpr ⟨mem_univ _, ?_, hne.map⟩, ?_⟩
    · intro x hx x' hx'
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_map.mp hx'
      change F.level (e (e.symm y)) = F.level (e (e.symm y'))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact flat y hy y' hy'
    · ext x
      simp
  · intro S _
    congr 2
    ext c
    simp only [mem_common, forall_mem_map]
    rfl

end Frame
end CliqueTopology
