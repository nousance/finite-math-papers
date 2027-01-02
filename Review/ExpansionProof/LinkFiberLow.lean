module

public import Review.ExpansionProof.LinkFiberSum
public import Review.ExpansionProof.LinkFiberCount
public import Review.ExpansionProof.LiftCanonical

@[expose] public section

/-! # Signed copy systems cover every sign array of rank at most three -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Module Expansion
open scoped Classical Matrix

variable {m n d k l : ℕ}

/-- A signed equality of rows extends from the actual columns to their span. -/
private theorem copy_of_rows {A : Board m n} {i j : Fin m} {a b : Bool}
    (h : Core.sign a • A.row i = Core.sign b • A.row j) :
    Core.CopyAt (Submodule.span ℝ (Set.range A.col)) i j := by
  have hp : Core.sign (if a then b else !b) = Core.sign a * Core.sign b := by
    cases a <;> cases b <;> norm_num [Core.sign, Review.ExpansionGeometry.sign]
  refine ⟨if a then b else !b, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, rfl⟩ := hz
    have ht : Core.sign a * A i t = Core.sign b * A j t := congrFun h t
    change A i t = _ * A j t
    rw [hp, mul_assoc, ← ht, ← mul_assoc, Core.sign_mul_self, one_mul]
  | zero => simp
  | add z w _ _ hz hw => simp [hz, hw, mul_add]
  | smul c z _ hz => simp [hz, mul_left_comm]

/-- Each row class contributes two distinct signs to the row span when
there is at least one column. Representatives come from the column span. -/
theorem twice_classes_le (x : SignArray m n) (hn : 0 < n) :
    2 * Lift.numClasses (Submodule.span ℝ (Set.range (signMatrix x).col)) ≤
      (Core.accepted (Submodule.span ℝ (Set.range (signMatrix x).row))).card := by
  let A := signMatrix x
  let V := Submodule.span ℝ (Set.range A.col)
  let W := Submodule.span ℝ (Set.range A.row)
  let R := univ.image (Lift.classRep V)
  have fixed (i : R) : Lift.classRep V i = i :=
    Partition.fixed (Lift.classRep_mem V rfl) i.property
  let g := fun q : Bool × ↥R => fun j => if q.1 then x q.2 j else !(x q.2 j)
  have hs (q : Bool × ↥R) : Core.signs (g q) = Core.sign q.1 • A.row q.2 := by
    funext j
    cases hq : q.1 <;> cases hx : x q.2 j <;>
      simp [g, A, Core.signs, Core.sign, Review.ExpansionGeometry.sign, signMatrix, hq, hx]
  have hi : Function.Injective g := by
    intro a b he
    have h : Core.sign a.1 • A.row a.2 = Core.sign b.1 • A.row b.2 := by
      rw [← hs, ← hs, he]
    have hr := (Lift.copy_iff_rep V _ _).mp (copy_of_rows h)
    rw [fixed, fixed] at hr
    have hij : a.2 = b.2 := Subtype.ext hr
    rw [hij] at h
    have hz : A.row b.2 ≠ 0 := by
      intro h0
      have he0 := congrFun h0 ⟨0, hn⟩
      change (if x b.2 ⟨0, hn⟩ then (1 : ℝ) else -1) = 0 at he0
      split at he0 <;> norm_num at he0
    exact Prod.ext (Review.ExpansionGeometry.sign_injective
      ((smul_left_inj hz).mp h)) hij
  have hsub : univ.image g ⊆ Core.accepted W := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := mem_image.mp hz
    rw [Core.mem_accepted, hs]
    exact W.smul_mem _ (Submodule.subset_span ⟨q.2, rfl⟩)
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, R, Lift.numClasses] using card_le_card hsub

/-- With no more classes than the rank, the canonical signed partition
has exactly the required number of blocks. -/
private theorem hits_of_classes {A : Board m n} (hd : d+k=m) (hr : A.rank = d)
    (hc : Lift.numClasses (Submodule.span ℝ (Set.range A.col)) ≤ d) :
    hits (Partition.family m k) A := by
  let V := Submodule.span ℝ (Set.range A.col)
  have hv : finrank ℝ V = d := (Matrix.finrank_span_range_col A).trans hr
  have ht : Lift.numClasses V = d := le_antisymm hc (hv.ge.trans (Lift.dim_le_numClasses V))
  exact ⟨_, Partition.mem_family.mpr ⟨d, Lift.system (Lift.signing V ht), hd, rfl⟩,
    fits_iff_le.mpr (Lift.le_system V ht)⟩

/-- At rank at most three either the rows or the columns are signed
copies of exactly d representatives. The two defects may differ. -/
theorem low_cover (hd : d+k=m) (he : d+l=n) (h3 : d ≤ 3) (x : SignArray m n)
    (hr : (signMatrix x).rank = d) :
    hits (Partition.family m k) (signMatrix x) ∨
      hits (Partition.family n l) (signMatrix x)ᵀ := by
  by_cases hc : Lift.numClasses (Submodule.span ℝ (Set.range (signMatrix x).col)) ≤ d
  · exact Or.inl (hits_of_classes hd hr hc)
  right
  by_cases hn : 0 < n
  · let W := Submodule.span ℝ (Set.range (signMatrix x).row)
    have hw : finrank ℝ W = d := (Matrix.finrank_span_range_row _).trans hr
    have hpow : 2^d ≤ 2*(d+1) := by interval_cases d <;> decide
    refine ⟨W, Partition.family_iff.mpr ⟨by rw [hw, he], ?_⟩,
      fun j => Submodule.subset_span ⟨j, rfl⟩⟩
    refine le_antisymm (Core.card_le W) ?_
    rw [hw]
    exact hpow.trans ((Nat.mul_le_mul_left 2 (Nat.lt_of_not_ge hc)).trans (twice_classes_le x hn))
  · exact hits_of_classes he ((Matrix.rank_transpose _).trans hr)
      ((Lift.numClasses_le _).trans (by omega))

/-- Inclusion and exclusion with the two one-side counts and the joint
count, valid even for zero dimensions. -/
theorem low_count (hd : d+k=m) (he : d+l=n) (h3 : d ≤ 3) :
    count m n d (fun _ => True) +
      (Partition.family m k).card * (Partition.family n l).card * fullCount d d =
    (Partition.family m k).card * fullCount d n + (Partition.family n l).card * fullCount d m := by
  let P := fun A : Board m n => hits (Partition.family m k) A
  let Q := fun A : Board m n => hits (Partition.family n l) Aᵀ
  have hall : count m n d (fun A => P A ∨ Q A) = count m n d (fun _ => True) := by
    unfold count
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, mem_univ, true_and, and_true]
    exact ⟨And.left, fun hr => ⟨hr, low_cover hd he h3 x hr⟩⟩
  have h := count_or d P Q
  rw [hall] at h
  dsimp only [P, Q] at h
  rw [both_count hd he (Subset.refl _) (Subset.refl _), row_count hd (Subset.refl _),
    col_count he (Subset.refl _)] at h
  exact h

end FiniteMath.Boundary.Links.Fiber
end
