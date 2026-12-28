module

public import Review.ExpansionProof.LiftCount

@[expose] public section

/-! # The canonical reduction and reconstruction of signed lifts

A signing specifies the partition and the signs of the nonrepresentatives.
A subset of representatives specifies the core positions. The remaining
representatives are independent free coordinates before duplication.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Correction Place
open scoped Classical

variable {m d k r s : ℕ} (q : Signing m k) (A : Labels k s) {T : Space s}

/-- Reconstruct an allowed space on the original labels. -/
def realize (T : Space s) : Space m :=
  liftSpace (system q) (inflate (labels_card A) T)

theorem realize_spanned_iff (he : k + d = m + r) :
    realize q A T ∈ spanned m d ↔ T ∈ spanned s r := by
  rw [realize, spanned_liftSpace he, spanned_inflate]

theorem realize_mem (he : k + d = m + r) (ht : T ∈ cores s r) :
    realize q A T ∈ spanned m d :=
  (realize_spanned_iff q A he).mpr (mem_filter.mp ht).1

theorem realize_distinct (ht : T ∈ cores s r) :
    inflate (labels_card A) T ∈ distinct k r :=
  (distinct_inflate _ _).mpr ((mem_cores_iff T).mp ht).1

theorem realize_active_reps (ht : T ∈ cores s r) :
    active (inflate (labels_card A) T) = A.val :=
  (active_inflate _ _).mpr ((mem_cores_iff T).mp ht).2

theorem numClasses_realize (ht : T ∈ cores s r) : numClasses (realize q A T) = k :=
  numClasses_lift q _ (mem_distinct.mp (realize_distinct A ht)).2

theorem signing_realize (ht : T ∈ cores s r) (hk : numClasses (realize q A T) = k) :
    signing (realize q A T) hk = q :=
  signing_lift q _ (mem_distinct.mp (realize_distinct A ht)).2
    (spanned_nonempty (mem_distinct.mp (realize_distinct A ht)).1) hk

theorem dim_realize : finrank ℝ (realize q A T) = finrank ℝ T + (k - s) := by
  rw [realize, dim_liftSpace, dim_inflate]

theorem card_realize : (accepted (realize q A T)).card = (accepted T).card * 2 ^ (k - s) := by
  rw [realize, card_liftSpace, card_inflate]

theorem coreDefect_realize (ht : T ∈ cores s r) : coreDefect (realize q A T) = r := by
  rw [coreDefect, numClasses_realize q A ht, dim_realize]
  have := (mem_cores.mp ht).2.1
  have := Place.size (labels (labels_card A))
  omega

theorem card_active_realize (ht : T ∈ cores s r) :
    (active (realize q A T)).card = m - k + (A.val ∪ copied (system q)).card := by
  rw [realize, card_active_liftSpace, realize_active_reps A ht]

theorem card_active_realize_le (ht : T ∈ cores s r) :
    (active (realize q A T)).card ≤ s + 2 * (m - k) := by
  have h := card_active_le (system q) (inflate (labels_card A) T)
  rwa [realize_active_reps A ht, labels_card] at h

theorem card_active_realize_eq_iff (ht : T ∈ cores s r) :
    (active (realize q A T)).card = s + 2 * (m - k) ↔
      Disjoint A.val (copied (system q)) ∧ Set.InjOn (system q).block ↑(deleted (system q)) := by
  have h := card_active_eq_iff (system q) (inflate (labels_card A) T)
  rwa [realize_active_reps A ht, labels_card] at h

theorem realize_eq_iff (ht : T ∈ cores s r) {q' : Signing m k} {A' : Labels k s}
    {T' : Space s} (ht' : T' ∈ cores s r) :
    realize q A T = realize q' A' T' ↔ q = q' ∧ A = A' ∧ T = T' := by
  constructor
  · intro he
    have hq : q = q' := by
      have h := signing_realize q A ht (numClasses_realize q A ht)
      have h' := signing_realize q' A' ht' (numClasses_realize q' A' ht')
      exact Subtype.ext (h.symm ▸ h' ▸ congrArg
        (fun X => (classRep X, classSign X)) he)
    subst q'
    have hu := liftSpace_injective (system q) he
    have ha : A = A' := Subtype.ext
      ((realize_active_reps A ht).symm.trans ((congrArg active hu).trans
        (realize_active_reps A' ht')))
    subst A'
    exact ⟨rfl, rfl, by simpa only [shrink_inflate] using congrArg (shrink (labels_card A)) hu⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem exists_realize {V : Space m} (hv : V ∈ spanned m d) :
    ∃ r s : ℕ, r ≤ d ∧ ∃ (q : Signing m (m - d + r)) (A : Labels (m - d + r) s)
      (T : Space s), T ∈ cores s r ∧ realize q A T = V := by
  let r := coreDefect V
  let k := m - d + r
  have he : k + d = m + r := by
    have := (mem_spanned.mp hv).2.1
    unfold k
    omega
  let W : layer m d k := ⟨V, mem_layer.mpr ⟨hv, numClasses_eq hv⟩⟩
  let U := readDistinct he W
  let s := (active U.val).card
  let X : distinctAt k r s := ⟨U.val, mem_distinctAt.mpr ⟨U.property, rfl⟩⟩
  refine ⟨r, s, coreDefect_le hv, readSigning W, activeLabels X, (readCore X).val,
    (readCore X).property, ?_⟩
  change liftSpace (system (readSigning W)) (placeCore (activeLabels X) (readCore X)).val = V
  rw [placeCore_readCore]
  exact congrArg Subtype.val (buildLayer_read he W)

end FiniteMath.Boundary.Expansion.Lift
end
