module

public import Review.LawProperProof.Columns

/-! A matrix satisfies some pattern with `k` marked rows as soon as `k` of its
rows vanish or are multiples of other rows. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Finset Matrix JSS.Moving
open scoped Classical

variable {α : Type} [LinearOrder α] [Fintype α] {β : Type} [Fintype β]
variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {k n : ℕ}

/-- Every column satisfies the pattern. -/
def Hit (f : Row α a) (X : Matrix α β ι) : Prop := ∀ j, Sat f (fun i => a (X i j))

def Occurs (a : ι → F) (k : ℕ) (X : Matrix α β ι) : Prop :=
  ∃ f ∈ patterns (α := α) (G := ratios a) univ k, Hit f X

theorem Hit.rank {f : Row α a} (hf : f ∈ patterns univ k) {X : Matrix α β ι} (h : Hit f X) :
    (X.map a).rank + k ≤ Fintype.card α := by
  obtain ⟨hf,hc⟩ := mem_patterns.mp hf
  let S := Submodule.span F (Set.range fun i : {i // f i = none} => (X.map a) i.val)
  have hall (i : α) : (X.map a) i ∈ S := by
    rcases e : f i with _ | _ | ⟨r,g⟩
    · exact Submodule.subset_span ⟨⟨i,e⟩,rfl⟩
    · have : (X.map a) i = 0 := funext fun j => (h j i).1 e
      rw [this]
      exact S.zero_mem
    · have : (X.map a) i = (g:F) • (X.map a) r := funext fun j => (h j i).2 r g e
      rw [this]
      exact S.smul_mem _ (Submodule.subset_span ⟨⟨r,(hf.2 i r g e).2.2⟩,rfl⟩)
  have h1 : (X.map a).rank ≤ Fintype.card {i // f i = none} := by
    rw [← Matrix.finrank_span_range_row]
    refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
      (finrank_range_le_card (R := F) (fun i : {i // f i = none} => (X.map a) i.val))
    rintro _ ⟨i,rfl⟩
    exact hall i
  have h2 : Fintype.card {i // f i = none} + #(marked f) = Fintype.card α := by
    rw [Fintype.card_subtype,marked,← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun i => f i = none)
  omega

/-- Two nonzero proportional rows. -/
private def Prop' (X : Matrix α β ι) (a : ι → F) (i r : α) : Prop :=
  (∃ j, a (X i j) ≠ 0) ∧ ∃ g : ratios a, ∀ j, a (X i j) = (g:F) * a (X r j)

private theorem prop_refl {X : Matrix α β ι} {i : α} (h : ∃ j, a (X i j) ≠ 0) : Prop' X a i i := by
  obtain ⟨j,hj⟩ := h
  exact ⟨⟨j,hj⟩,⟨1,mem_ratios.mpr ⟨X i j,X i j,hj,hj,div_self hj⟩⟩,fun _ => (one_mul _).symm⟩

private theorem prop_of_eq {X : Matrix α β ι} {i r : α} {c : F} (h : ∃ j, a (X i j) ≠ 0)
    (hc : ∀ j, a (X i j) = c * a (X r j)) : Prop' X a i r := by
  obtain ⟨j,hj⟩ := h
  have hr : a (X r j) ≠ 0 := fun e => hj (by rw [hc j,e,mul_zero])
  refine ⟨⟨j,hj⟩,⟨c,mem_ratios.mpr ⟨X i j,X r j,hj,hr,?_⟩⟩,hc⟩
  rw [hc j,mul_div_cancel_right₀ _ hr]

private theorem prop_ne {X : Matrix α β ι} {i r : α} (h : Prop' X a i r) : ∃ j, a (X r j) ≠ 0 := by
  obtain ⟨⟨j,hj⟩,g,hg⟩ := h
  exact ⟨j,fun e => hj (by rw [hg j,e,mul_zero])⟩

private theorem prop_symm {X : Matrix α β ι} {i r : α} (h : Prop' X a i r) : Prop' X a r i := by
  obtain ⟨_,g,hg⟩ := id h
  have h0 : (g:F) ≠ 0 := fun e => excludes_zero a (e ▸ g.property)
  exact prop_of_eq (c := (g:F)⁻¹) (prop_ne h) fun j => by rw [hg j,inv_mul_cancel_left₀ h0]

private theorem prop_trans {X : Matrix α β ι} {i r s : α} (h : Prop' X a i r) (h' : Prop' X a r s) :
    Prop' X a i s := by
  obtain ⟨hi,g,hg⟩ := h
  obtain ⟨_,g',hg'⟩ := h'
  exact prop_of_eq (c := g*g') hi fun j => by rw [hg j,hg' j,mul_assoc]

theorem occurs_of_rows {X : Matrix α β ι} (p : Finset α) (hp : #p = k)
    (h : ∀ i ∈ p, (∀ j, a (X i j) = 0) ∨ ∃ r ∉ p, ∃ c : F, ∀ j, a (X i j) = c * a (X r j)) :
    Occurs a k X := by
  let N : Finset α := {i | (∀ j, a (X i j) = 0) ∨ ∃ r < i, Prop' X a i r}
  have hN {i : α} : i ∈ N ↔ (∀ j, a (X i j) = 0) ∨ ∃ r < i, Prop' X a i r := by simp [N]
  have ne_of {i : α} (hi : i ∉ N) : ∃ j, a (X i j) ≠ 0 := by
    by_contra! hn
    exact hi (hN.mpr (Or.inl hn))
  have pick (i : α) (hi : i ∉ N) : ∃ r ∉ p, Prop' X a i r := by
    by_cases hip : i ∈ p
    · rcases h i hip with h0 | ⟨r,hr,c,hc⟩
      · exact (hi (hN.mpr (Or.inl h0))).elim
      · exact ⟨r,hr,prop_of_eq (ne_of hi) hc⟩
    · exact ⟨i,hip,prop_refl (ne_of hi)⟩
  have hcard : #Nᶜ ≤ #pᶜ := by
    choose! g hg using pick
    apply card_le_card_of_injOn g
    · intro i hi
      exact mem_coe.mpr (mem_compl.mpr (hg i (mem_compl.mp hi)).1)
    · intro i hi l hl e
      have hi := mem_compl.mp hi
      have hl := mem_compl.mp hl
      have hrel : Prop' X a i l := prop_trans (hg i hi).2 (e ▸ prop_symm (hg l hl).2)
      rcases lt_trichotomy i l with hlt | heq | hlt
      · exact (hl (hN.mpr (Or.inr ⟨i,hlt,prop_symm hrel⟩))).elim
      · exact heq
      · exact (hi (hN.mpr (Or.inr ⟨l,hlt,hrel⟩))).elim
  have hk : k ≤ #N := by
    rw [card_compl,card_compl] at hcard
    have := card_le_univ N
    have := card_le_univ p
    omega
  obtain ⟨T,hT,hTk⟩ := exists_subset_card_eq hk
  have rep (i : α) (hi : i ∈ T) (h0 : ¬∀ j, a (X i j) = 0) :
      ∃ r : α, ∃ g : ratios a, r < i ∧ r ∉ N ∧ ∀ j, a (X i j) = (g:F) * a (X r j) := by
    obtain ⟨r₀,hr₀,hprop⟩ := (hN.mp (hT hi)).resolve_left h0
    let C : Finset α := {r | Prop' X a i r}
    have hC : C.Nonempty := ⟨r₀,by simp [C,hprop]⟩
    have hm : Prop' X a i (C.min' hC) := by
      have := C.min'_mem hC
      simpa [C] using this
    obtain ⟨_,g,hg⟩ := id hm
    refine ⟨C.min' hC,g,(C.min'_le r₀ (by simp [C,hprop])).trans_lt hr₀,?_,hg⟩
    intro hn
    rcases hN.mp hn with hz | ⟨s,hs,hrel⟩
    · obtain ⟨j,hj⟩ := prop_ne hm
      exact hj (hz j)
    · exact absurd (C.min'_le s (by simpa [C] using prop_trans hm hrel)) (not_le.mpr hs)
  have rep' (i : α) (hi : i ∈ T) : ∃ mk : Option (α × ratios a), ((∀ j, a (X i j) = 0) ∧ mk = none) ∨
      ∃ r g, mk = some (r,g) ∧ r < i ∧ r ∉ N ∧ ∀ j, a (X i j) = (g:F) * a (X r j) := by
    by_cases h0 : ∀ j, a (X i j) = 0
    · exact ⟨none,Or.inl ⟨h0,rfl⟩⟩
    · obtain ⟨r,g,h⟩ := rep i hi h0
      exact ⟨some (r,g),Or.inr ⟨r,g,rfl,h⟩⟩
  choose! mk hr using rep'
  let f : Row α a := fun i => if i ∈ T then some (mk i) else none
  refine ⟨f,mem_patterns.mpr ⟨⟨fun i hi => (hi (mem_univ i)).elim,?_⟩,?_⟩,?_⟩
  · intro i s c hf
    unfold f at hf
    split at hf
    · rename_i hi
      rw [Option.some.injEq] at hf
      rcases hr i hi with ⟨_,h0⟩ | ⟨r,g,h1,h2,h3,_⟩
      · rw [h0] at hf
        exact absurd hf (by simp)
      · rw [h1] at hf
        simp only [Option.some.injEq,Prod.mk.injEq] at hf
        obtain ⟨rfl,rfl⟩ := hf
        exact ⟨mem_univ _,h2,ite_eq_right (fun h => h3 (hT h))⟩
    · simp at hf
  · have : marked f = T := by
      ext i
      rw [mem_marked]
      unfold f
      by_cases hi : i ∈ T <;> simp [hi]
    rw [this,hTk]
  · intro j i
    unfold f
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi]
      rcases hr i hi with ⟨h1,h2⟩ | ⟨r,g,h1,_,_,h4⟩
      · rw [h2]
        exact ⟨fun _ => h1 j,fun r g h => by simp at h⟩
      · rw [h1]
        refine ⟨fun h => by simp at h,fun s c h => ?_⟩
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact h4 j
    · simp [hi]

end JSS.Proper
