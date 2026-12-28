module

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

/-! # Counting closed spaces on fixed and variable sets of labels -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

variable {m S : ℕ} {D : Bool} {I : Finset (Fin m)} {V W : Core.Space m}

/-- The accepted grid patterns on a prescribed set of coordinates. -/
def patterns (D : Bool) (I : Finset (Fin m)) (V : Core.Space m) : Finset (I → Fin 3) :=
  univ.filter fun y => ∃ x : Word m, grid D x ∧ wordVec x ∈ V ∧ ∀ i : I, x i = y i

/-- The ambient grid must be kept in this restriction even if some letters have
zero probability. Outside `I` the space on the right imposes no constraints. -/
theorem le_of_patterns_subset (hc : closed D V) (ha : active W ⊆ I)
    (hs : patterns D I V ⊆ patterns D I W) : V ≤ W := by
  rw [← hc]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, ⟨hg, hx⟩, rfl⟩
  have h : (fun i : I => x i) ∈ patterns D I V :=
    mem_filter.mpr ⟨mem_univ _, x, hg, hx, fun _ => rfl⟩
  obtain ⟨y, _, hy, he⟩ := (mem_filter.mp (hs h)).2
  refine (mem_iff_of_active_eq (V := W) (x := wordVec y) ?_).mp hy
  intro i hi
  have he' : y i = x i := he ⟨i, ha hi⟩
  simp [wordVec, vector, he']

/-- A bound independent of the ambient dimension, also used for counting
all predecessors of a fixed witness. -/
theorem card_of_supported_in (D : Bool) (I : Finset (Fin m)) (F : Finset (Core.Space m))
    (h : ∀ V ∈ F, closed D V ∧ active V ⊆ I) :
    F.card ≤ 2^(3^I.card) := by
  have hi : Set.InjOn (patterns D I) (F : Set (Core.Space m)) := by
    intro V hV W hW he
    exact le_antisymm (le_of_patterns_subset (h V hV).1 (h W hW).2 he.le)
      (le_of_patterns_subset (h W hW).1 (h V hV).2 he.ge)
  rw [← card_image_of_injOn hi]
  simpa only [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    card_le_univ (F.image (patterns D I))

private def labels (S : ℕ) (I : Finset (Fin m)) (j : Fin S) : Option (Fin m) :=
  if h : j.val < I.card then some (I.equivFin.symm ⟨j.val, h⟩).val else none

private theorem mem_iff_labels (hI : I.card ≤ S) (i : Fin m) :
    i ∈ I ↔ ∃ j : Fin S, labels S I j = some i := by
  constructor
  · intro hi
    let j := I.equivFin ⟨i, hi⟩
    refine ⟨⟨j.val, j.isLt.trans_le hI⟩, ?_⟩
    rw [labels, dite_eq_left j.isLt]
    simp [j]
  · rintro ⟨j, hj⟩
    unfold labels at hj
    split at hj
    · exact (Option.some.inj hj) ▸ (I.equivFin.symm _).property
    · contradiction

private theorem label_count (m S : ℕ) :
    (univ.filter fun I : Finset (Fin m) => I.card ≤ S).card ≤ (m+1)^S := by
  let L := univ.filter fun I : Finset (Fin m) => I.card ≤ S
  have hi : Set.InjOn (labels S) (L : Set (Finset (Fin m))) := by
    intro I hI J hJ he
    ext i
    rw [mem_iff_labels (mem_filter.mp hI).2, mem_iff_labels (mem_filter.mp hJ).2, he]
  rw [← card_image_of_injOn hi]
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] using
    card_le_univ (L.image (labels S))

/-- There are at most `(m+1)^S` placements, including supports shorter
than `S`, and a bounded number of grid patterns for each placement. -/
theorem card_of_bounded_support (D : Bool) (S : ℕ) (F : Finset (Core.Space m))
    (h : ∀ V ∈ F, closed D V ∧ (active V).card ≤ S) :
    F.card ≤ 2^(3^S) * (m+1)^S := by
  let L := univ.filter fun I : Finset (Fin m) => I.card ≤ S
  have hm : ∀ V ∈ F, active V ∈ L :=
    fun V hV => mem_filter.mpr ⟨mem_univ _, (h V hV).2⟩
  refine (card_le_mul_card_image_of_maps_to hm (2^(3^S)) ?_).trans
    (Nat.mul_le_mul_left _ (label_count m S))
  intro I hI
  refine (card_of_supported_in D I _ ?_).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (mem_filter.mp hI).2))
  intro V hV
  obtain ⟨hV, he⟩ := mem_filter.mp hV
  exact ⟨(h V hV).1, he.le⟩

theorem supported_count_nat (D : Bool) (m S : ℕ) :
    Fintype.card (Supported D m S) ≤ 2^(3^S) * (m+1)^S := by
  let F := (univ : Finset (Supported D m S)).image Subtype.val
  have he : F.card = Fintype.card (Supported D m S) := by
    unfold F
    rw [card_image_of_injective _ Subtype.val_injective, card_univ]
  rw [← he]
  refine card_of_bounded_support D S F ?_
  intro V hV
  obtain ⟨W, _, rfl⟩ := mem_image.mp hV
  exact W.property

theorem supported_count (D : Bool) (S : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (Fintype.card (Supported D m S) : ℝ) ≤ C * ((m : ℝ)+1)^S := by
  refine ⟨(2 : ℝ)^(3^S : ℕ), by positivity, fun m => ?_⟩
  exact_mod_cast supported_count_nat D m S

end FiniteMath.Boundary.Expansion
end
