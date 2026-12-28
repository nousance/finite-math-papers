module

public import Review.ExpansionProof.LiftGainExtrema
public import Review.ExpansionProof.LiftGainSigma
public import Review.ExpansionProof.LeadersDefs
public import Review.ExpansionProof.SixLabelConverse

@[expose] public section

/-!
# Geometric descriptions of the two sign-spanned leading families

The core labels are representatives. Every deleted copy in a leading
family goes to an unused representative, with different copies going
to different representatives. Thus the additional blocks are isolated
signed pairs, and all unused singleton labels remain free.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Core Classes Finset Place Correction Sixth.FourCube
open scoped Classical

variable {m k s d r : ℕ} {V : Space m}

theorem equation_core (i : Fin 5) (σ : Fin 5 → Bool) : equationSpace i σ ∈ cores 5 1 :=
  (cores_five_circuit_iff.mpr ⟨σ,fun _ => Iff.rfl⟩).1

theorem exists_equation_core {T : Space 5} (ht : T ∈ cores 5 1) :
    ∃ i σ, equationSpace i σ = T := by
  rw [cores_five_eq] at ht
  obtain ⟨p,-,hp⟩ := mem_image.mp ht
  exact ⟨p.1,p.1.insertNth (α := fun _ => Bool) true p.2,hp⟩

/-- The only possible gain is at the doubled coefficient. Copying any
other label leaves its contribution unchanged. -/
theorem gain_realize_equation (q : Signing m k) (A : Labels k 5) (i : Fin 5) (σ : Fin 5 → Bool) :
    gain (realize q A (equationSpace i σ)) =
      if labels (labels_card A) (.inl i) ∈ copied (system q) then 0 else 3/2 :=
  gain_realize_five q A (equation_core i σ) (forcedZero_equation i σ)

theorem gain_positive_iff :
    V ∈ spanned m d ∧ gain V = 3/2 ↔
      ∃ (k : ℕ) (q : Signing m k) (A : Labels k 5) (i : Fin 5) (σ : Fin 5 → Bool),
        k+d = m+1 ∧ labels (labels_card A) (.inl i) ∉ copied (system q) ∧
          realize q A (equationSpace i σ) = V := by
  constructor
  · rintro ⟨hv,hg⟩
    have hd := (mem_spanned.mp hv).2.1
    obtain ⟨r,s,hr,q,A,T,ht,rfl⟩ := exists_realize hv
    obtain ⟨he,i,hi,hii⟩ := (gain_realize_iff q A ht).mp hg
    have hs : s = 5 := by have := core_profile ht; omega
    subst r s
    obtain ⟨σ,hσ⟩ := cores_five_circuit ht hi
    exact ⟨_,q,A,i,σ,by omega,hii,by rw [show equationSpace i σ = T from
      (Submodule.ext hσ).symm]⟩
  · rintro ⟨k,q,A,i,σ,hd,hi,rfl⟩
    exact ⟨realize_mem q A hd (equation_core i σ),by simp [gain_realize_equation,hi]⟩

/-- There are no copies at all at defect one. -/
theorem spanned_one_iff :
    V ∈ spanned m 1 ↔
      ∃ (A : Labels m 5) (i : Fin 5) (σ : Fin 5 → Bool),
        inflate (labels_card A) (equationSpace i σ) = V := by
  constructor
  · intro hv
    obtain ⟨ha,hg⟩ := spanned_one hv
    have hdef := (gain_positive_support hv hg).1
    have hnum : numClasses V = m := by
      have := (mem_spanned.mp hv).2.1
      rw [numClasses_eq hv,hdef]
      omega
    have hin : Set.InjOn (classRep V) ↑(univ : Finset (Fin m)) := by
      apply card_image_iff.mp
      rw [card_fin]
      exact hnum
    have hn : NoCopies V := fun i j h =>
      hin (mem_univ i) (mem_univ j) ((copy_iff_rep V i j).mp h)
    let A : Labels m 5 := ⟨active V,mem_powersetCard.mpr ⟨subset_univ _,ha⟩⟩
    have ht : shrink (labels_card A) V ∈ cores 5 1 := by
      rw [mem_cores_iff,← distinct_inflate (labels_card A),inflate_shrink _ V le_rfl]
      exact ⟨mem_distinct.mpr ⟨hv,hn⟩,active_shrink _ _ rfl⟩
    obtain ⟨i,σ,he⟩ := exists_equation_core ht
    exact ⟨A,i,σ,by rw [he,inflate_shrink _ V le_rfl]⟩
  · rintro ⟨A,i,σ,rfl⟩
    exact (spanned_inflate _ _).mpr (mem_filter.mp (equation_core i σ)).1

def isolatedPairs (q : Signing m k) (A : Labels k s) : Prop :=
  Disjoint A.val (copied (system q)) ∧ Set.InjOn (system q).block ↑(deleted (system q))

theorem isolatedPairs.count {q : Signing m k} {A : Labels k s} (h : isolatedPairs q A)
    (hd : k+d = m+r) : (copied (system q)).card = d-r := by
  rw [copied,card_image_iff.mpr h.2,card_deleted]
  omega

theorem large_iff :
    V ∈ Leaders.large m d ↔
      ∃ (k : ℕ) (q : Signing m k) (A : Labels k 8) (T : Space 8),
        k+d = m+2 ∧ Equal224 T ∧ isolatedPairs q A ∧ realize q A T = V := by
  rw [Leaders.mem_large]
  constructor
  · rintro ⟨hv,ha⟩
    have hd := (mem_spanned.mp hv).2.1
    obtain ⟨r,s,hr,q,A,T,ht,rfl⟩ := exists_realize hv
    have he := coreDefect_top hv ha
    rw [coreDefect_realize q A ht] at he
    have hs : s = 8 := by
      have := card_active_realize_le q A ht
      have := core_profile ht
      omega
    subst r s
    exact ⟨_,q,A,T,by omega,mem_cores_eight.mp ht,
      (card_active_realize_eq_iff q A ht).mp (by omega),rfl⟩
  · rintro ⟨k,q,A,T,hd,hT,hp,rfl⟩
    have ht := mem_cores_eight.mpr hT
    have hk := num_blocks_le (system q)
    exact ⟨realize_mem q A hd ht,by rw [(card_active_realize_eq_iff q A ht).mpr hp]; omega⟩

theorem middle_iff :
    V ∈ Leaders.middle m d ↔
      ∃ (k : ℕ) (q : Signing m k) (A : Labels k 5) (i : Fin 5) (σ : Fin 5 → Bool),
        k+d = m+1 ∧ isolatedPairs q A ∧ realize q A (equationSpace i σ) = V := by
  rw [Leaders.mem_middle]
  constructor
  · rintro ⟨hv,ha,hg⟩
    obtain ⟨k,q,A,i,σ,hd,-,rfl⟩ := gain_positive_iff.mp ⟨hv,hg⟩
    have hk := num_blocks_le (system q)
    exact ⟨k,q,A,i,σ,hd,(card_active_realize_eq_iff q A (equation_core i σ)).mp
      (by omega),rfl⟩
  · rintro ⟨k,q,A,i,σ,hd,hp,rfl⟩
    have ht := equation_core i σ
    have hk := num_blocks_le (system q)
    refine ⟨realize_mem q A hd ht,?_,?_⟩
    · rw [(card_active_realize_eq_iff q A ht).mpr hp]
      omega
    · rw [gain_realize_disjoint q A ht hp.1]
      simp

end FiniteMath.Boundary.Expansion.Lift
end
