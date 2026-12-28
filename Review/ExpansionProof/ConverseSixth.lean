module

public import Review.ExpansionProof.Converse
public import Review.ExpansionProof.Sixth

@[expose] public section

/-! # The two explicit six-term discrepancies and the fair square gap -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Expansion.Sixth

theorem six_deltas (t : ℕ) :
    tailDelta false (2+2-1) 2 2 t 0 0 = tail (t+2) - sixTerms (t+2) 1 ∧
    pointDelta false (2+2-1) 2 2 t 0 0 = point (t+2) - sixTerms (t+2) 0 := by
  have hB : (1/2 : ℝ)^(2+2-1:ℕ) = 1/8 := by norm_num
  have hp : pos 0 0 = 1/2 := by simp [pos]
  have hq : neg 0 0 = 1/2 := by simp [neg]
  unfold tailDelta pointDelta
  rw [hB, hp, hq, show 2+1 = (3:ℕ) by decide, sides_point, sides_tail]
  simp only [tail, point, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff, and_self]

/-- Either of the two six-term formulas with a strictly smaller error
base implies the pair-free singularity gap, and conversely. -/
theorem six_transfer :
    let S := limsup (fun n : ℕ =>
      (prob 0 (1/2) (1/2) (fun x : Sample n n => ¬full (mat x) ∧ pairFree x)) ^ ((n:ℝ)⁻¹))
      atTop
    (limsup (fun n : ℕ => |tail n - sixTerms n 1| ^ ((n:ℝ)⁻¹)) atTop < 1/8 ↔ S < 1/2) ∧
    (limsup (fun n : ℕ => |point n - sixTerms n 0| ^ ((n:ℝ)⁻¹)) atTop < 1/8 ↔ S < 1/2) := by
  obtain ⟨ht, hp⟩ := fair_transfer false (by decide : 0 < 2) (by decide : 0 < 2)
  have hB : (1/2 : ℝ)^(2+2-1:ℕ) = 1/8 := by norm_num
  rw [hB, reindex 2 (fun t _ => |tailDelta false (2+2-1) 2 2 t 0 0|)] at ht
  rw [hB, reindex 2 (fun t _ => |pointDelta false (2+2-1) 2 2 t 0 0|)] at hp
  constructor
  · rw [← limsup_nat_add _ 2]
    simpa only [expBase, fun t => (six_deltas t).1] using ht
  · rw [← limsup_nat_add _ 2]
    simpa only [expBase, fun t => (six_deltas t).2] using hp

end FiniteMath.Boundary.Converse
end
