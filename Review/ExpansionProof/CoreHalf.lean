module
public import Review.ExpansionProof.CoreEdges

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m k : ℕ}

/-!
# Nonternary pivot presentations at half the cube

If just one row of the graph has a nonternary coefficient, at most four
free inputs can be active without a copy. Every outside active input
must have a distinct copy among the other pivots. This gives the
support bound 2d + 3 and the reduction to ternary presentations
on every active, copy-free core with at least five free inputs.
-/

open Expansion (active mem_active)

def CopyAt (V : Space m) (i j : Fin m) : Prop :=
  ∃ b, ∀ x ∈ V, x i = sign b * x j

def Reduced (V : Space m) : Prop :=
  (∀ i, i ∈ active V) ∧ ∀ i j, CopyAt V i j → i = j

namespace Chart

variable {V : Space m} (P : Chart V k)

def inputs := (accepted V).image P.project

def pivots : Finset (Fin m) := (univ.image P.idx)ᶜ

@[simp] theorem card_inputs : P.inputs.card = (accepted V).card := P.card_project

@[simp] theorem card_pivots : P.pivots.card = m-k := by
  rw [pivots,card_compl,card_image_of_injective _ P.idx.injective,card_univ,Fintype.card_fin,Fintype.card_fin]

@[simp] theorem mem_pivots {i : Fin m} :
    i ∈ P.pivots ↔ ∀ j, P.idx j ≠ i := by simp [pivots]

theorem subset_valid (i : Fin m) : P.inputs ⊆ valid (P.form i) :=
  fun _ h => mem_valid.mpr (P.mem_project.mp h i)

theorem form_of_mem {y : Fin m → Bool} (h : y ∈ accepted V) (i : Fin m) :
    P.form i (signs (P.project y)) = sign (y i) := by
  rw [P.form_apply, ← P.read_signs y (mem_accepted.mp h),LinearEquiv.symm_apply_apply]
  rfl

@[simp] theorem coeff_idx (j l : Fin k) :
    coeff (P.form (P.idx j)) l = if j = l then 1 else 0 := by
  rw [coeff, P.form_idx, Pi.single_apply]

theorem pivot_of_bad {i : Fin m} {j : Fin k} (h : ¬ ternary (coeff (P.form i) j)) :
    i ∈ P.pivots := by
  rw [mem_pivots]
  rintro l rfl
  apply h
  rw [P.coeff_idx]
  split <;> simp [ternary]

theorem saturates {i : Fin m} {j : Fin k} (h : ¬ ternary (coeff (P.form i) j))
    (hm : 2 ^ k ≤ 2 * (accepted V).card) :
    P.inputs = valid (P.form i) ∧ (support (P.form i)).card ≤ 4 := by
  obtain ⟨he,hf⟩ := saturation h (by rw [P.card_inputs]; exact hm) (P.subset_valid i)
  exact ⟨he,support_le_four h (by rwa [← he])⟩

/-- A nonzero coefficient at a free input that can be switched throughout the
successful set forces a signed copy on its span. -/
theorem copy_of_switch {i : Fin m} {j : Fin k}
    (hs : signSpan V = V) (hn : coeff (P.form i) j ≠ 0)
    (hne : P.inputs.Nonempty) (hf : ∀ x ∈ P.inputs, flipAt j x ∈ P.inputs) :
    CopyAt V i (P.idx j) := by
  have he (x) (hx : x ∈ P.inputs) :=
    valid_edge (P.subset_valid i hx) (P.subset_valid i (hf x hx)) hn
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,hb⟩ : ∃ b, coeff (P.form i) j = sign b := by
    rcases (he x hx).1 with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  refine ⟨b, ?_⟩
  intro y hy
  have hy' : y ∈ signSpan V := hs.symm ▸ hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,hu,rfl⟩ := hz
    have h := (he _ (mem_image_of_mem _ hu)).2
    rw [P.form_of_mem hu, hb] at h
    exact h
  | zero => simp
  | add z w _ _ hz hw => simp [hz, hw, mul_add]
  | smul a z _ hz => simp [hz,mul_left_comm]

/-- An active free index has to appear in some pivot. -/
theorem exists_pivot {j : Fin k} (ha : P.idx j ∈ active V) :
    ∃ i ∈ P.pivots, coeff (P.form i) j ≠ 0 := by
  by_contra! h
  apply mem_active.mp ha
  have he : Pi.single (P.idx j) (1:ℝ) = (P.read.symm (Pi.single j 1)).val := by
    funext i
    change _ = coeff (P.form i) j
    by_cases hi : i ∈ P.pivots
    · rw [h i hi, Pi.single_eq_of_ne (Ne.symm (P.mem_pivots.mp hi j))]
    · rw [P.mem_pivots] at hi
      push Not at hi
      obtain ⟨l,rfl⟩ := hi
      simp only [P.coeff_idx,Pi.single_apply,P.idx.injective.eq_iff]
  rw [he]
  exact (P.read.symm _).property

theorem copied_outside {i : Fin m} (he : P.inputs = valid (P.form i))
    (hs : signSpan V = V) (hne : P.inputs.Nonempty) {j : Fin k}
    (hj : j ∉ support (P.form i)) (ha : P.idx j ∈ active V) :
    ∃ t ∈ P.pivots.erase i, CopyAt V t (P.idx j) := by
  have hz : coeff (P.form i) j = 0 := by simpa using hj
  obtain ⟨t,ht,hn⟩ := P.exists_pivot ha
  refine ⟨t,mem_erase.mpr ⟨fun h => hn (h.symm ▸ hz),ht⟩,
    P.copy_of_switch hs hn hne ?_⟩
  intro x hx
  rw [he] at hx ⊢
  simpa only [mem_valid,form_flip,hz,mul_zero,sub_zero] using hx

theorem unique_copy_input {i : Fin m} {j l : Fin k}
    (hj : CopyAt V i (P.idx j)) (hl : CopyAt V i (P.idx l)) : j = l := by
  obtain ⟨a,ha⟩ := hj
  obtain ⟨b,hb⟩ := hl
  by_contra hne
  let x := P.read.symm (Pi.single j 1)
  have h := (ha x.val x.property).symm.trans (hb x.val x.property)
  rw [← P.read_apply x,← P.read_apply x,show P.read x = _ from P.read.apply_symm_apply _] at h
  simp [Ne.symm hne] at h

theorem support_bound_of_bad {i : Fin m} {j : Fin k}
    (h : ¬ ternary (coeff (P.form i) j)) (hm : 2 ^ k ≤ 2 * (accepted V).card)
    (hs : signSpan V = V) :
    (active V).card ≤ 2 * (m-k) + 3 := by
  obtain ⟨he,hc⟩ := P.saturates h hm
  have hne : P.inputs.Nonempty := by
    rw [← card_pos, P.card_inputs]
    have : 0 < 2 ^ k := by positivity
    omega
  let S := support (P.form i)
  let T := univ.filter (fun l => l ∉ S ∧ P.idx l ∈ active V)
  have ht (l : Fin k) : ∃ t, l ∈ T → t ∈ P.pivots.erase i ∧ CopyAt V t (P.idx l) := by
    by_cases hl : l ∈ T
    · obtain ⟨t,ht,hcopy⟩ := P.copied_outside he hs hne
        (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
      exact ⟨t,fun _ => ⟨ht,hcopy⟩⟩
    · exact ⟨i,fun h => (hl h).elim⟩
  choose t ht using ht
  have ht' : T.card ≤ (P.pivots.erase i).card := by
    apply card_le_card_of_injOn t (fun l hl => (ht l hl).1)
    intro l hl r hr heq
    exact P.unique_copy_input (ht l hl).2 (heq.symm ▸ (ht r hr).2)
  have hsub : active V ⊆ P.pivots ∪ (S.image P.idx ∪ T.image P.idx) := by
    intro a ha
    by_cases hp : a ∈ P.pivots
    · exact mem_union_left _ hp
    rw [P.mem_pivots] at hp
    push Not at hp
    obtain ⟨l,rfl⟩ := hp
    apply mem_union_right
    by_cases hl : l ∈ S
    · exact mem_union_left _ (mem_image_of_mem _ hl)
    exact mem_union_right _ (mem_image_of_mem _ (show l ∈ T from
      mem_filter.mpr ⟨mem_univ _,hl,ha⟩))
  have hu := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) _))
  have hh := card_erase_add_one (P.pivot_of_bad h)
  change S.card ≤ 4 at hc
  rw [P.card_pivots] at hu hh
  omega

theorem ternary_of_reduced (hm : 2 ^ k ≤ 2 * (accepted V).card)
    (hs : signSpan V = V) (hr : Reduced V) (hk : 5 ≤ k) (i : Fin m) (j : Fin k) :
    ternary (coeff (P.form i) j) := by
  by_contra h
  obtain ⟨he,hc⟩ := P.saturates h hm
  have hne : P.inputs.Nonempty := by
    rw [← card_pos, P.card_inputs]
    have : 0 < 2 ^ k := by positivity
    omega
  have hall : support (P.form i) = univ := by
    apply eq_univ_of_forall
    intro l
    by_contra h'
    obtain ⟨t,ht,ht'⟩ := P.copied_outside he hs hne h' (hr.1 (P.idx l))
    exact P.mem_pivots.mp (mem_erase.mp ht).2 l (hr.2 _ _ ht').symm
  rw [hall,card_univ,Fintype.card_fin] at hc
  omega

end Chart

end FiniteMath.Boundary.Core
end
