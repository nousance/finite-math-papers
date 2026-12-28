module

public import Review.ExpansionProof.LinkEventDefs
public import Review.ExpansionProof.LinkMass
public import Review.ExpansionProof.ExpansionIncidence

@[expose] public section

/-!
# Uniform comparison over all subfamilies of signed copy systems

A subfamily can lose mass through multiple counting only to the extent
that the full family does. To impose an exact rank event, also pay for
the difference between the tail and the point probabilities.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Expansion
open scoped Classical

variable {n k : ℕ} {r p b : ℝ} {F G : Finset (Core.Space n)} {x : Sample n n}

/-- For either grid, the listed two-sided event at the maximal cutoff is
the occurrence of a signed copy system in at least one orientation. -/
theorem seen_family_iff (D : Bool) :
    seen (Partition.family n k) x ↔ eitherSide D ((1/2 : ℝ)^k) k k x := by
  constructor
  · rintro ⟨V, hV, hv | hv⟩
    · exact Or.inl ⟨OrderDual.toDual ⟨V, listed_iff_family.mpr hV⟩, hv⟩
    · exact Or.inr ⟨OrderDual.toDual ⟨V, listed_iff_family.mpr hV⟩, hv⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨space i, listed_iff_family.mp (space_listed i), Or.inl hi⟩
    · exact ⟨space i, listed_iff_family.mp (space_listed i), Or.inr hi⟩

theorem seen_tail (hF : F ⊆ Partition.family n k) (hx : seen F x) : rankEvent false k x := by
  obtain ⟨V, hV, h⟩ := hx
  have hd := ((listed_iff_family (D := true)).mpr (hF hV)).2.1
  change (realMat x).rank + k ≤ n
  rcases h with h | h
  · exact (Nat.add_le_add_right (rank_le_of_occurs h) k).trans hd
  · rw [← Matrix.rank_transpose, ← realMat_transpose]
    exact (Nat.add_le_add_right (rank_le_of_occurs h) k).trans hd

/-- For a square, the two orientations have equal marginal probabilities. -/
theorem seen_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (F : Finset (Core.Space n)) :
    prob r p b (seen F) ≤ 2 * (∑ V ∈ F, actual r p b V ^ n) := by
  refine (prob_exists_mem_le hr hp hb F
    (fun V x => occurs V x ∨ occurs V (transpose x))).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun V _ => ?_
  refine (prob_or_le hr hp hb (occurs V) (fun x => occurs V (transpose x))).trans_eq ?_
  rw [prob_transpose (occurs V), prob_occurs, two_mul]

/-- Apply the same union bound to the complement inside G. No factor
depending on the number of possible subfamilies is incurred. -/
theorem seen_error_mono (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hF : F ⊆ G) :
    |prob r p b (seen F) - 2 * (∑ V ∈ F, actual r p b V ^ n)| ≤
      |prob r p b (seen G) - 2 * (∑ V ∈ G, actual r p b V ^ n)| := by
  have hcover (y : Sample n n) (hy : seen G y) : seen F y ∨ seen (G \ F) y := by
    obtain ⟨V, hV, hv⟩ := hy
    by_cases h : V ∈ F
    · exact Or.inl ⟨V, h, hv⟩
    exact Or.inr ⟨V, mem_sdiff.mpr ⟨hV, h⟩, hv⟩
  have hu := (prob_mono hr hp hb hcover).trans (prob_or_le hr hp hb _ _)
  have hs := sum_sdiff hF (f := fun V => actual r p b V ^ n)
  rw [abs_of_nonpos (sub_nonpos.mpr (seen_le hr hp hb F)),
    abs_of_nonpos (sub_nonpos.mpr (seen_le hr hp hb G))]
  linarith only [hu, hs, seen_le hr hp hb (G \ F)]

/-- All the witnesses in F imply the tail rank event. Restricting to
a point can remove at most the difference of the two rank probabilities. -/
theorem rank_seen_error (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (point : Bool) (hF : F ⊆ Partition.family n k) :
    |prob r p b (fun x => rankEvent point k x ∧ seen F x) -
      2 * (∑ V ∈ F, actual r p b V ^ n)| ≤
      |prob r p b (seen (Partition.family n k)) -
        2 * (∑ V ∈ Partition.family n k, actual r p b V ^ n)| +
      (prob r p b (rankEvent (m := n) (n := n) false k) -
        prob r p b (rankEvent (m := n) (n := n) point k)) := by
  let R := rankEvent (m := n) (n := n) point k
  let U := rankEvent (m := n) (n := n) false k
  have hsub (x : Sample n n) (hx : R x ∨ seen F x) : U x := by
    rcases hx with h | h
    · change (realMat x).rank + k ≤ n
      unfold R rankEvent at h
      split at h
      · exact h.le
      · exact h
    exact seen_tail hF h
  have h₀ := prob_mono hr hp hb hsub
  have h₁ := prob_union_inter r p b R (seen F)
  have h₂ : prob r p b (fun x => R x ∧ seen F x) ≤ prob r p b (seen F) :=
    prob_mono hr hp hb (fun _ h => h.2)
  have h₃ := seen_le hr hp hb F
  refine le_trans ?_ (add_le_add (seen_error_mono hr hp hb hF) le_rfl)
  rw [abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₃)), abs_of_nonpos (sub_nonpos.mpr h₃)]
  change -(prob r p b (fun x => R x ∧ seen F x) - _) ≤ _ + (prob r p b U - prob r p b R)
  linarith only [h₀, h₁]

end FiniteMath.Boundary.Links
end
