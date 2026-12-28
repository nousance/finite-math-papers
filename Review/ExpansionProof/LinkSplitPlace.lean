module

public import Review.ExpansionProof.PartitionSupport
public import Review.ExpansionProof.ExpansionClosure

@[expose] public section

/-! # Placing signed copy systems with their actual masses

Restrict each copy system to its active labels. Reattaching the other
labels supplies a free factor of total mass one, so any function of the
column mass can be summed on a fixed support first.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Core Expansion Expansion.Partition Expansion.Place
open scoped Classical

variable {m s : ℕ} {r p b : ℝ}

/-- The only possible active sizes at defect two are three and four.
On the active labels there must be at least one block. -/
theorem family_two_support {V : Space m} (hv : V ∈ family m 2) :
    (active V).card = 3 ∨ (active V).card = 4 := by
  have hu := Partition.active_bound hv
  have hi : shrink (I := active V) rfl V ∈ family (active V).card 2 := by
    rw [← inflate_family (J := active V) rfl, inflate_shrink _ V (Subset.refl _)]
    exact hv
  obtain ⟨k, C, hk, _⟩ := mem_family.mp hi
  have hl : 0 < k := Fin.pos (C.block ⟨0, by omega⟩)
  omega

/-- The prescribed active set is counted once, independent of its numbering. -/
theorem family_mass_on (t : ℕ) {J : Finset (Fin m)} (h : J.card = s)
    (hlaw : r+p+b = 1) (f : ℝ → ℝ) :
    (∑ V ∈ (family m t).filter (fun V => active V = J), f (actual r p b V)) =
      ∑ U ∈ fullFamily s t, f (actual r p b U) := by
  refine sum_bij' (fun V _ => shrink h V) (fun U _ => inflate h U) ?_ ?_ ?_ ?_ ?_
  · intro V hv
    obtain ⟨hc, ha⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨?_, active_shrink h V ha⟩
    rwa [← inflate_family h, inflate_shrink h V ha.le]
  · intro U hu
    obtain ⟨hc, ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(inflate_family h).mpr hc, (active_inflate h U).mpr ha⟩
  · exact fun V hv => inflate_shrink h V (mem_filter.mp hv).2.le
  · exact fun U _ => shrink_inflate h U
  · intro V hv
    have he := actual_inflate h hlaw (shrink h V)
    rw [inflate_shrink h V (mem_filter.mp hv).2.le] at he
    exact congrArg f he

/-- The placement formula includes impossible support sizes through
the zero binomial coefficient. -/
theorem family_mass_at (m t s : ℕ) (hlaw : r+p+b = 1) (f : ℝ → ℝ) :
    (∑ V ∈ (family m t).filter (fun V => (active V).card = s), f (actual r p b V)) =
      (m.choose s : ℝ) * ∑ U ∈ fullFamily s t, f (actual r p b U) := by
  let A := (family m t).filter fun V => (active V).card = s
  let T := powersetCard s (univ : Finset (Fin m))
  have ht : ∀ V ∈ A, active V ∈ T :=
    fun V hv => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hv).2⟩
  rw [← sum_fiberwise_of_maps_to ht]
  trans ∑ _ ∈ T, ∑ U ∈ fullFamily s t, f (actual r p b U)
  · refine sum_congr rfl fun J hJ => ?_
    have hj : J.card = s := (mem_powersetCard.mp hJ).2
    have he : A.filter (fun V => active V = J) = (family m t).filter (fun V => active V = J) := by
      ext V
      simp only [A, mem_filter]
      exact ⟨fun ⟨⟨hv, _⟩, ha⟩ => ⟨hv, ha⟩,
        fun ⟨hv, ha⟩ => ⟨⟨hv, by rw [ha, hj]⟩, ha⟩⟩
    rw [he, family_mass_on t hj hlaw]
  · rw [sum_const, nsmul_eq_mul]
    simp only [T, card_powersetCard, card_fin]

theorem family_two_split (m : ℕ) (f : Space m → ℝ) :
    (∑ V ∈ family m 2, f V) =
      (∑ V ∈ (family m 2).filter (fun V => (active V).card = 3), f V) +
      (∑ V ∈ (family m 2).filter (fun V => (active V).card = 4), f V) := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun V hv => ?_
  rcases family_two_support hv with h | h <;> simp [h]

theorem family_two_placement (m : ℕ) (hlaw : r+p+b = 1) (f : ℝ → ℝ) :
    (∑ V ∈ family m 2, f (actual r p b V)) =
      (m.choose 3 : ℝ) * (∑ U ∈ fullFamily 3 2, f (actual r p b U)) +
      (m.choose 4 : ℝ) * (∑ U ∈ fullFamily 4 2, f (actual r p b U)) := by
  rw [family_two_split, family_mass_at m 2 3 hlaw f, family_mass_at m 2 4 hlaw f]

end FiniteMath.Boundary.Links
end
