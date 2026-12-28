module

public import Review.ExpansionProof.MarkedDefs
public import Review.ExpansionProof.PartitionPairs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset Function Core Partition Sixth.Triples
open scoped Classical

/-! # A distinguished block on a fully active set of labels

Fix the name and the label set of the distinguished block. The other
blocks are an arbitrary assignment on the complement, with their names
renumbered by skipping the distinguished one. This bijection preserves
every one of their sizes.
-/

variable {s k l : ℕ} {J : Finset (Fin s)}

def fiber (u : Fin s → Fin k) (j : Fin k) := univ.filter (fun i => u i = j)

def sizes (u : Fin s → Fin k) (j : Fin k) := (fiber u j).card

theorem mem_fiber {u : Fin s → Fin k} {i : Fin s} {j : Fin k} :
    i ∈ fiber u j ↔ u i = j := by simp [fiber]

theorem mem_assignments {u : Fin s → Fin k} :
    u ∈ assignments s k ↔ ∀ j, 2 ≤ sizes u j := by
  simp only [assignments, mem_filter, mem_univ, true_and, sizes, fiber]

theorem sum_sizes (u : Fin s → Fin k) : ∑ j, sizes u j = s := by
  simp only [sizes, fiber, sum_card_fiberwise_eq_card_filter, mem_univ, filter_true, card_fin]

theorem sizes_le {u : Fin s → Fin (k+1)} (hu : u ∈ assignments s (k+1)) (j : Fin (k+1)) :
    sizes u j + 2*k ≤ s := by
  have hs := sum_sizes u
  rw [Fin.sum_univ_succAbove _ j] at hs
  have he := sum_le_sum (s := univ) (fun i _ => mem_assignments.mp hu (j.succAbove i))
  rw [sum_const, smul_eq_mul, card_fin] at he
  omega

variable (j : Fin (k+1)) (hJ : J.card = l)

def addBlock (v : Fin (s-l) → Fin k) (i : Fin s) : Fin (k+1) :=
  if hi : i ∈ J then j else j.succAbove (v ((Place.outside hJ).symm ⟨i, hi⟩))

theorem addBlock_out (v : Fin (s-l) → Fin k) (i : Fin (s-l)) :
    addBlock j hJ v (Place.outside hJ i).val = j.succAbove (v i) := by
  rw [addBlock, dite_eq_right (Place.outside hJ i).property]
  simp

theorem fiber_addBlock (v : Fin (s-l) → Fin k) : fiber (addBlock j hJ v) j = J := by
  ext i
  rw [mem_fiber]
  by_cases hi : i ∈ J <;> simp [addBlock, hi, Fin.succAbove_ne]

theorem sizes_addBlock (v : Fin (s-l) → Fin k) :
    sizes (addBlock j hJ v) ∘ j.succAbove = sizes v := by
  funext b
  symm
  change (fiber v b).card = (fiber (addBlock j hJ v) (j.succAbove b)).card
  refine card_bij (fun i _ => (Place.outside hJ i).val) ?_ ?_ ?_
  · intro i hi
    rw [mem_fiber, addBlock_out, mem_fiber.mp hi]
  · intro i _ i' _ he
    exact (Place.outside hJ).injective (Subtype.ext he)
  · intro i hi
    rw [mem_fiber] at hi
    have hn : i ∉ J := by
      intro h
      rw [addBlock, dite_eq_left h] at hi
      exact j.ne_succAbove _ hi
    obtain ⟨r, hr⟩ := (Place.outside hJ).surjective ⟨i, hn⟩
    have he : (Place.outside hJ r).val = i := congrArg Subtype.val hr
    refine ⟨r, mem_fiber.mpr ?_, he⟩
    rw [← he, addBlock_out, Fin.succAbove_inj] at hi
    exact hi

theorem addBlock_iff (v : Fin (s-l) → Fin k) :
    addBlock j hJ v ∈ assignments s (k+1) ↔ 2 ≤ l ∧ v ∈ assignments (s-l) k := by
  have hs : sizes (addBlock j hJ v) j = l := by rw [sizes, fiber_addBlock, hJ]
  have hb (b) : sizes (addBlock j hJ v) (j.succAbove b) = sizes v b :=
    congrFun (sizes_addBlock j hJ v) b
  rw [mem_assignments, mem_assignments]
  constructor
  · exact fun h => ⟨hs ▸ h j, fun b => hb b ▸ h (j.succAbove b)⟩
  · rintro ⟨hl, hv⟩ b
    by_cases he : b = j
    · rwa [he, hs]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq he
      rw [hb]
      exact hv a

theorem addBlock_injective : Injective (addBlock j hJ) := by
  intro u v he
  funext i
  have h := congrFun he (Place.outside hJ i).val
  rwa [addBlock_out, addBlock_out, Fin.succAbove_inj] at h

include hJ in
theorem exists_addBlock {u : Fin s → Fin (k+1)} (hu : fiber u j = J) :
    ∃ v, addBlock j hJ v = u := by
  have hn (i : Fin (s-l)) : u (Place.outside hJ i).val ≠ j := by
    intro he
    have hi := mem_fiber.mpr he
    rw [hu] at hi
    exact (Place.outside hJ i).property hi
  choose v hv using fun i => Fin.exists_succAbove_eq (hn i)
  refine ⟨v, ?_⟩
  funext i
  by_cases hi : i ∈ J
  · rw [addBlock, dite_eq_left hi]
    exact (mem_fiber.mp (hu.symm ▸ hi)).symm
  · obtain ⟨r, hr⟩ := (Place.outside hJ).surjective ⟨i, hi⟩
    have he : (Place.outside hJ r).val = i := congrArg Subtype.val hr
    rw [← he, addBlock_out, hv]

variable (g : ℕ → ℕ) (F : (Fin k → ℕ) → ℕ)

include hJ in
theorem sum_fixed_set (hl : 2 ≤ l) :
    (∑ u ∈ (assignments s (k+1)).filter (fun u => fiber u j = J),
      g (sizes u j) * F (sizes u ∘ j.succAbove)) =
      g l * ∑ v ∈ assignments (s-l) k, F (sizes v) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun v _ => addBlock j hJ v) ?_
    (fun _ _ _ _ h => addBlock_injective j hJ h) ?_ ?_
  · exact fun v hv => mem_filter.mpr ⟨(addBlock_iff j hJ v).mpr ⟨hl, hv⟩, fiber_addBlock j hJ v⟩
  · intro u hu
    obtain ⟨hv, he⟩ := mem_filter.mp hu
    obtain ⟨v, rfl⟩ := exists_addBlock j hJ he
    exact ⟨v, ((addBlock_iff j hJ v).mp hv).2, rfl⟩
  · intro v _
    rw [sizes_addBlock, show sizes (addBlock j hJ v) j = l by rw [sizes, fiber_addBlock, hJ]]

theorem sum_fixed_size (hl : 2 ≤ l) :
    (∑ u ∈ (assignments s (k+1)).filter (fun u => sizes u j = l),
      g (sizes u j) * F (sizes u ∘ j.succAbove)) =
      s.choose l * (g l * ∑ v ∈ assignments (s-l) k, F (sizes v)) := by
  let S := (assignments s (k+1)).filter (fun u => sizes u j = l)
  let T := powersetCard l (univ : Finset (Fin s))
  have ht : ∀ u ∈ S, fiber u j ∈ T :=
    fun u hu => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hu).2⟩
  have hc : T.card = s.choose l := by simp [T]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun J hj => ?_
  have hJ : J.card = l := (mem_powersetCard.mp hj).2
  have he : S.filter (fun u => fiber u j = J) =
      (assignments s (k+1)).filter (fun u => fiber u j = J) := by
    ext u
    simp only [S, mem_filter]
    exact ⟨fun ⟨⟨hu, _⟩, h⟩ => ⟨hu, h⟩,
      fun ⟨hu, h⟩ => ⟨⟨hu, by rw [sizes, h, hJ]⟩, h⟩⟩
  rw [he, sum_fixed_set j hJ g F hl]

/-- The index a is the defect of the distinguished block. -/
theorem sum_fixed_name (t : ℕ) (hs : t + k + 1 = s) :
    (∑ u ∈ assignments s (k+1), g (sizes u j) * F (sizes u ∘ j.succAbove)) =
      ∑ a ∈ Icc 1 t, s.choose (a+1) *
        (g (a+1) * ∑ v ∈ assignments (s-(a+1)) k, F (sizes v)) := by
  have ht : ∀ u ∈ assignments s (k+1), sizes u j - 1 ∈ Icc 1 t := by
    intro u hu
    have hle := sizes_le hu j
    have hge := mem_assignments.mp hu j
    rw [mem_Icc]
    omega
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun a ha => ?_
  have hl : 1 ≤ a := (mem_Icc.mp ha).1
  have he : (assignments s (k+1)).filter (fun u => sizes u j - 1 = a) =
      (assignments s (k+1)).filter (fun u => sizes u j = a+1) := by
    ext u
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    omega
  rw [he, sum_fixed_size j g F (by omega : 2 ≤ a+1)]

end FiniteMath.Boundary.Expansion.Marked
end
