module

public import Review.ExpansionProof.ClassCount
public import Review.ExpansionProof.TableRows

@[expose] public section

/-!
# Ordered sizes and masses for the weighted count

Keeping the sizes ordered makes the multiplicities uniform, including
equal sizes. The denominator is the number of codes for each space.
-/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset
open scoped Classical

abbrev Record := (ℕ × ℕ × ℕ) × ℝ

def records : Finset Record :=
  {((2,2,0),1/4), ((2,4,0),3/16), ((4,2,0),3/16),
   ((2,6,0),5/32), ((6,2,0),5/32), ((2,8,0),35/256), ((8,2,0),35/256),
   ((4,4,0),9/64), ((1,1,1),1/4),
   ((1,1,3),3/16), ((1,3,1),3/16), ((3,1,1),3/16),
   ((1,1,5),5/32), ((1,5,1),5/32), ((5,1,1),5/32),
   ((1,1,7),35/256), ((1,7,1),35/256), ((7,1,1),35/256),
   ((1,3,3),9/64), ((3,1,3),9/64), ((3,3,1),9/64), ((2,2,2),5/32),
   ((2,2,4),1/8), ((2,4,2),1/8), ((4,2,2),1/8)}

variable {i j k : ℕ} {p : ℝ}

theorem mem_records : ((i,j,k),p) ∈ records ↔ StrictRow i j k p ∨ EighthRow i j k ∧ p = 1/8 := by
  simp only [records,mem_insert,mem_singleton,Prod.mk.injEq,and_assoc,or_assoc,StrictRow,
    StrictShapes,EighthRow,or_and_right]

theorem record_of_mass (hi : 0 < i) (hj : 0 < j) (hb : i+j+k ≤ 16)
    (hm : 1/8 ≤ mass i j k) : ((i,j,k),mass i j k) ∈ records := by
  rw [mem_records]
  rcases hm.eq_or_lt with h|h
  · exact Or.inr ⟨(mass_eighth_iff hi hj hb).mp h.symm,h.symm⟩
  · exact Or.inl ((mass_strict_iff hi hj hb _).mp ⟨h,rfl⟩)

private theorem record_bounds (h : ((i,j,k),p) ∈ records) :
    0 < i ∧ 0 < j ∧ i+j+k ≤ 16 := by
  rw [mem_records] at h
  rcases h with h|⟨h,-⟩
  · unfold StrictRow StrictShapes at h
    casesm* _ ∨ _
    all_goals
      rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨rfl,rfl,rfl,-⟩
      decide
  · unfold EighthRow at h
    casesm* _ ∨ _
    all_goals
      rcases ‹_ ∧ _ ∧ _› with ⟨rfl,rfl,rfl⟩
      decide

theorem record_spec (h : ((i,j,k),p) ∈ records) :
    0 < i ∧ 0 < j ∧ mass i j k = p ∧ (1/8 < p ∨ p = 1/8 ∧ i+j+k = 8) := by
  obtain ⟨hi,hj,hb⟩ := record_bounds h
  refine ⟨hi,hj,?_⟩
  rcases mem_records.mp h with hs|⟨he,rfl⟩
  · obtain ⟨hl,hm⟩ := (mass_strict_iff hi hj hb p).mpr hs
    exact ⟨hm,Or.inl hl⟩
  · refine ⟨(mass_eighth_iff hi hj hb).mpr he,Or.inr ⟨rfl,?_⟩⟩
    rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rfl

def contribution (s : ℕ) (g : ℝ → ℝ) (r : Record) : ℝ :=
  let i := r.1.1
  let j := r.1.2.1
  let k := r.1.2.2
  if s = i+j+k then (multiplicity i j k : ℝ) * (g r.2 / (if k = 0 then 8 else 12)) else 0

end FiniteMath.Boundary.Classes
end
