module

public import Review.ExpansionProof.LinkEventDefs
public import Review.ExpansionProof.LinkMass
public import Review.ExpansionProof.ExpansionIncidence
public import Review.ExpansionProof.PartitionSupport

@[expose] public section

/-!
# Occurrences of a selected family of row relations

At exact row deficiency the column span determines the occurring space.
At greater deficiency the sum of the marginal probabilities can overcount.
Charge each selected space at most the difference between the probabilities
of the tail and the point.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Module Expansion
open scoped Classical

variable {m n k : ℕ} {x : Sample m n} {V : Core.Space m} {F : Finset (Core.Space m)}
  {r p b : ℝ}

/-- Any occurring system of the required defect is the entire column span
when the sample has exactly that deficiency. -/
theorem row_span_eq (hV : V ∈ Partition.family m k) (hr : rankEvent true k x)
    (hx : occurs V x) : Submodule.span ℝ (Set.range (realMat x).col) = V := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hx j
  · rw [Matrix.finrank_span_range_col]
    change (realMat x).rank + k = m at hr
    have := (Partition.family_iff.mp hV).1
    omega

/-- The exact-deficiency restriction makes the union disjoint. -/
theorem row_point_sum (r p b : ℝ) (n : ℕ) (hF : F ⊆ Partition.family m k) :
    prob r p b (fun x : Sample m n => rankEvent true k x ∧ ∃ V ∈ F, occurs V x) =
    ∑ V ∈ F, prob r p b (fun x : Sample m n => rankEvent true k x ∧ occurs V x) := by
  simp only [prob]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : rankEvent true k x ∧ ∃ V ∈ F, occurs V x
  · rw [ite_eq_left he]
    obtain ⟨hr, V, hV, hv⟩ := he
    rw [sum_eq_single_of_mem V hV, ite_eq_left (And.intro hr hv)]
    intro U hU hne
    apply ite_eq_right
    exact fun h => hne ((row_span_eq (hF hU) hr h.2).symm.trans (row_span_eq (hF hV) hr hv))
  · rw [ite_eq_right he]
    symm
    exact sum_eq_zero fun V hV => ite_eq_right (fun h => he ⟨h.1, V, hV, h.2⟩)

/-- A finite comparison that also applies before specialization to fair signs. -/
theorem row_loss (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (point : Bool) (hF : F ⊆ Partition.family m k) :
    |prob r p b (fun x : Sample m n => rankEvent point k x ∧ ∃ V ∈ F, occurs V x) -
        ∑ V ∈ F, actual r p b V ^ n| ≤
      F.card * (prob r p b (rankEvent (m := m) (n := n) false k) -
        prob r p b (rankEvent (m := m) (n := n) true k)) := by
  let R := rankEvent (m := m) (n := n) true k
  let T := rankEvent (m := m) (n := n) false k
  let E := fun point x => rankEvent point k x ∧ ∃ V ∈ F, occurs V (x : Sample m n)
  have hu : prob r p b (E point) ≤ ∑ V ∈ F, actual r p b V ^ n := by
    refine le_trans (prob_mono hr hp hb (fun _ h => h.2)) ?_
    simpa only [prob_occurs] using
      prob_exists_mem_le hr hp hb F (fun V (x : Sample m n) => occurs V x)
  have hl : prob r p b (E true) ≤ prob r p b (E point) := by
    apply prob_mono hr hp hb
    rintro x ⟨hx, hv⟩
    exact ⟨by cases point; exact Eq.le hx; exact hx, hv⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu), neg_sub]
  refine (sub_le_sub_left hl _).trans ?_
  rw [show E true = _ from rfl, row_point_sum r p b n hF, ← sum_sub_distrib,
    ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro V hV
  have hsub (x : Sample m n) (hx : R x ∨ occurs V x) : T x := by
    rcases hx with he|he
    · exact Eq.le he
    exact (Nat.add_le_add_right (rank_le_of_occurs he) k).trans_eq
      (Partition.family_iff.mp (hF hV)).1
  have h := prob_union_inter r p b R (occurs V)
  rw [prob_occurs] at h
  change _ - prob r p b (fun x => R x ∧ occurs V x) ≤ prob r p b T - prob r p b R
  linarith only [h, prob_mono hr hp hb hsub]

/-- An explicit polynomial bound, uniform in the short side. -/
theorem row_card_le (hmn : m < n) (hF : F ⊆ Partition.family m k) :
    F.card ≤ (∑ s ∈ range (2*k+1), Partition.aCoeff k s) * n^(2*k) := by
  refine (card_le_card hF).trans ?_
  rw [Partition.card_family, Partition.A_choose, sum_mul]
  apply sum_le_sum
  intro s hs
  rw [mul_comm (m.choose s)]
  refine Nat.mul_le_mul_left _ ((Nat.choose_le_pow m s).trans ?_)
  exact (Nat.pow_le_pow_left hmn.le s).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hs)))

end FiniteMath.Boundary.Links
end
