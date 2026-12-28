module

public import Review.ExpansionProof.LiftGainCore

@[expose] public section

/-!
# Support and gain of every sign-spanned lift

A core on s labels and of defect r adds at most two active labels for
each of the d-r omitted copies. The two extreme supports require all
the omitted copies to be disjoint pairs outside the core.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Core Finset Module Place Correction
open scoped Classical

variable {m k d r s : ℕ} {V : Space m} {T : Space s}

theorem gain_options (q : Signing m k) (A : Labels k s) (ht : T ∈ cores s r) :
    gain (realize q A T) = 0 ∨ gain (realize q A T) = 3/2 ∧ r = 1 := by
  by_cases hr : r = 1
  · have hs : s = 5 := by have := core_profile ht; omega
    subst s r
    obtain ⟨i,-,hc,-⟩ := cores_five_forcedZero ht
    have hn := card_pos.mp (show 0 < (forcedZero T i).card by omega)
    rw [gain_realize_five q A ht hn]
    split <;> simp
  · exact Or.inl (gain_realize_zero q A ht hr)

theorem support_profile (hv : V ∈ spanned m d) :
    d+4 ≤ (active V).card ∧ (active V).card ≤ 2*d+4 ∧
    (gain V = 0 ∨ gain V = 3/2 ∧ coreDefect V = 1 ∧ (active V).card ≤ 2*d+3) ∧
    ((active V).card = 2*d+4 → coreDefect V = 2) := by
  have hd := (mem_spanned.mp hv).2.1
  obtain ⟨r,s,hr,q,A,T,ht,rfl⟩ := exists_realize hv
  have hp := core_profile ht
  have hu := card_active_realize_le q A ht
  have hl : m - (m-d+r) + s ≤ (active (realize q A T)).card := by
    rw [card_active_realize q A ht]
    have h : A.val.card ≤ (A.val ∪ copied (system q)).card := card_le_card subset_union_left
    rw [labels_card] at h
    omega
  rw [coreDefect_realize q A ht]
  refine ⟨by omega,by omega,?_,fun _ => by omega⟩
  rcases gain_options q A ht with h|⟨h,h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,h',by omega⟩

theorem gain_spanned (hv : V ∈ spanned m d) : gain V = 0 ∨ gain V = 3/2 :=
  (support_profile hv).2.2.1.imp_right And.left

theorem active_spanned_le (hv : V ∈ spanned m d) : (active V).card ≤ 2*d+4 :=
  (support_profile hv).2.1

theorem coreDefect_top (hv : V ∈ spanned m d) (ha : (active V).card = 2*d+4) :
    coreDefect V = 2 := (support_profile hv).2.2.2 ha

theorem gain_top (hv : V ∈ spanned m d) (ha : (active V).card = 2*d+4) :
    gain V = 0 := by
  rcases (support_profile hv).2.2.1 with h|⟨-,-,h⟩
  · exact h
  · omega

theorem gain_positive_support (hv : V ∈ spanned m d) (hg : gain V = 3/2) :
    coreDefect V = 1 ∧ (active V).card ≤ 2*d+3 := by
  rcases (support_profile hv).2.2.1 with h|h
  · norm_num [h] at hg
  · exact h.2

theorem coreDefect_next (hv : V ∈ spanned m d) (_ha : (active V).card = 2*d+3)
    (hg : gain V = 3/2) : coreDefect V = 1 := (gain_positive_support hv hg).1

theorem spanned_one (hv : V ∈ spanned m 1) : (active V).card = 5 ∧ gain V = 3/2 := by
  have hl := (support_profile hv).1
  obtain ⟨r,s,hr,q,A,T,ht,rfl⟩ := exists_realize hv
  have hp := core_profile ht
  have hu := card_active_realize_le q A ht
  have he := (card_active_realize_eq_iff q A ht).mp (by omega)
  rw [gain_realize_disjoint q A ht he.1,ite_eq_left (show r = 1 by omega)]
  exact ⟨by omega,rfl⟩

private theorem full_iff_copied (C : SignedCopy m k) (U : Space k)
    (hmax : (active U).card + 2*(m-k) ≤ m) :
    active (liftSpace C U) = univ ↔
      (copied C).card = m-k ∧ active U = (copied C)ᶜ := by
  constructor
  · intro ha
    have hu := card_active_le C U
    have he : (active (liftSpace C U)).card = (active U).card + 2*(m-k) := by
      rw [ha,card_fin] at hu ⊢
      omega
    obtain ⟨hd,hc⟩ := (card_active_eq_iff C U).mp he
    refine ⟨(card_image_iff.mpr hc).trans (card_deleted C),?_⟩
    ext j
    rw [mem_compl]
    constructor
    · exact fun hj => disjoint_left.mp hd hj
    · intro hj
      have hh := (active_rep C U j).mp (show C.rep j ∈ active (liftSpace C U) by simp [ha])
      exact (mem_union.mp hh).resolve_right hj
  · rintro ⟨-,he⟩
    apply eq_univ_of_card
    have h := num_blocks_le C
    have hu : (copied C)ᶜ ∪ copied C = univ := by
      ext i
      simp only [mem_union,mem_compl,mem_univ,iff_true]
      exact (Classical.em _).symm
    rw [card_active_liftSpace,he,hu,card_fin,Fintype.card_fin]
    omega

theorem top_iff (q : Signing m k) (U : Space k)
    (hd : k+d = m+2) (hu : U ∈ distinct k 2) (hs : m = 2*d+4) :
    active (liftSpace (system q) U) = univ ↔
      (copied (system q)).card = m-k ∧ active U = (copied (system q))ᶜ := by
  have := active_distinct_le hu
  have := num_blocks_le (system q)
  exact full_iff_copied _ _ (by omega)

theorem next_iff (q : Signing m k) (U : Space k)
    (hd : k+d = m+1) (hu : U ∈ distinct k 1) (hs : m = 2*d+3) :
    active (liftSpace (system q) U) = univ ∧ gain (liftSpace (system q) U) = 3/2 ↔
      (copied (system q)).card = m-k ∧ active U = (copied (system q))ᶜ := by
  have ha := active_distinct_one hu
  have hk := num_blocks_le (system q)
  rw [full_iff_copied _ _ (by omega)]
  refine and_iff_left_of_imp ?_
  intro h
  have hdis : Disjoint (active U) (copied (system q)) := by
    rw [h.2]
    exact disjoint_left.mpr fun _ hi => mem_compl.mp hi
  rw [gain_lift_of_disjoint _ _ hdis,gain_distinct hu]
  simp

end FiniteMath.Boundary.Expansion.Lift
end
