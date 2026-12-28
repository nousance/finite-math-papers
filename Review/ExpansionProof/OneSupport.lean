module

public import Review.ExpansionProof.OneLongDefs
public import Review.ExpansionProof.SpanSelection
public import Review.ExpansionProof.LocalRank

@[expose] public section

/-! # A single long relation suffices at any fixed row deficiency -/

namespace FiniteMath.Boundary.OneSide

open Finset
open scoped Classical Matrix

variable {t a l s : ℕ}

/-- A deterministic alternative. Short pivots, when present, cost no probability.
Deleting one decreases the required row defect by one. A surviving long relation
extends by zero and a surviving local witness extends by the pivot. -/
theorem long_of_no_witness {x : Sample (t+a) l}
    (hr : (realMat x).rank ≤ t) (hl : ¬rowLocal a s x) : longEvent t s x := by
  induction a with
  | zero =>
    exact (hl ⟨∅, by simp, by simpa using
      (Matrix.rank_le_card_height ((realMat x).submatrix
        (fun i : ↥(∅ : Finset (Fin (t+0))) => i.val) id))⟩).elim
  | succ a ih =>
    refine ⟨hr, ?_⟩
    by_cases h : rowLocal 1 s x
    · obtain ⟨i, I, hI, hi, hp⟩ := local_pivot h
      have hr' : (realMat (dropRow i x)).rank ≤ t :=
        (Matrix.rank_submatrix_le (realMat x) i.succAbove id).trans hr
      have hl' : ¬rowLocal a s (dropRow i x) := fun hw => hl (local_restore hI hi hp hw)
      obtain ⟨_, u, hu, hs⟩ := ih hr' hl'
      have hu' : normal (subSample i.succAbove id x) u :=
        (normal_iff_vecMul_eq_zero _ _).mpr hu
      refine ⟨padRows i.succAbove u, (normal_iff_vecMul_eq_zero _ _).mp
        (hu'.padRows_of_strip Fin.succAbove_right_injective), ?_⟩
      rwa [twoSupport_padRows Fin.succAbove_right_injective]
    · have hf : ¬ full (mat x) := by
        rw [full_iff_real_rank_eq]
        change (realMat x).rank ≠ t + (a+1)
        omega
      obtain ⟨u, hunit, hu⟩ := (not_full_iff_exists_normal x).mp hf
      have hne : u ≠ 0 := by
        rintro rfl
        simp at hunit
      exact ⟨u, (normal_iff_vecMul_eq_zero _ _).mp hu, hu.long_support hne h⟩

end FiniteMath.Boundary.OneSide
