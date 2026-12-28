module

public import Review.ExpansionProof.SevenLabelProduct
public import Review.ExpansionProof.ChartClasses
public import Review.ExpansionProof.Table

@[expose] public section

/-!
# Some chart must be nonternary at seven labels

At mass one eighth, a fully active class presentation would require
the block sizes 2, 2, 4 in some order. They do not sum to seven.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth.Seven

open Module Finset Core Classes
open scoped Classical

theorem nonternary (V : Space 7) (hv : V ∈ family) :
    ∃ (P : Chart V 5), ∃ i j, ¬ ternary (coeff (P.form i) j) := by
  by_contra! ht
  obtain ⟨hd, ha, -⟩ := mem_family.mp hv
  have hf := (mem_filter.mp hv).2
  have hex := exists_chart V
  rw [hd] at hex
  obtain ⟨P⟩ := hex
  obtain ⟨f, b, hp, h⟩ := coverage_of_ternary P rfl ha ht
  rw [← h, fair_plane] at hf
  have hsum := sum_card_block f
  have hr := (mass_eighth_iff (card_pos.mpr hp.1) (card_pos.mpr hp.2)
    (k := (block f 2).card) (by omega)).mp hf
  unfold EighthRow at hr
  omega

/-- The classification is a genuine bijection of labelled real subspaces. -/
def classification : Data ≃ ↥family :=
  Equiv.ofBijective assemble ⟨assemble_injective, by
    rintro ⟨V, hv⟩
    obtain ⟨P, i, j, h⟩ := nonternary V hv
    obtain ⟨S, b, U, hu, he⟩ := exists_lift hv P h
    exact ⟨(S, b, ⟨U, hu⟩), Subtype.ext he⟩⟩

theorem card_family :
    family.card = 21 * (2 * (fourSpaces 5).card) := by
  have h := (Fintype.card_congr classification).symm
  rwa [Fintype.card_coe, Fintype.card_prod, Labels.count,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h

end FiniteMath.Boundary.Expansion.Sixth.Seven
end
