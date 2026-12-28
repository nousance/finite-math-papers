module

public import Review.ExpansionProof.PlaceSupport
public import Review.ExpansionProof.SixthDefs

@[expose] public section

/-! # Binomial placement of the sign-closed spaces

Number each candidate active set exactly once. Restriction and extension
then give inverse bijections with the fully active spaces on fixed labels.
This counts the spaces themselves, independent of symmetries in any
equations used to present them.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Core Place
open scoped Classical

variable {m s : ℕ} {I : Finset (Fin m)} (h : I.card = s)
  (d : ℕ) (U : Space s) (V : Space m) {A : Type*} [AddCommMonoid A]

theorem inflate_mem_planes : inflate h U ∈ planes m d ↔ U ∈ planes s d := by
  simp only [mem_planes, defect_inflate, fair_inflate]
  have hn (hf : 1/8 ≤ fair U) : (accepted U).Nonempty := by
    rw [← card_pos]
    have := cutoff_iff.mp hf
    have : 0 < 2 ^ s := by positivity
    omega
  constructor
  · exact fun ⟨hc, hd, hf⟩ => ⟨(closed_inflate h U (hn hf)).mp hc, hd, hf⟩
  · exact fun ⟨hc, hd, hf⟩ => ⟨(closed_inflate h U (hn hf)).mpr hc, hd, hf⟩

theorem shrink_mem_planes (ha : active V ⊆ I) :
    shrink h V ∈ planes s d ↔ V ∈ planes m d := by
  rw [← inflate_mem_planes h, inflate_shrink h V ha]

include h in
theorem sum_planes_fiber (f : ℝ → A) :
    (∑ V ∈ (planes m d).filter (fun V => active V = I), f (fair V)) =
      ∑ U ∈ (planes s d).filter (fun U => active U = univ), f (fair U) := by
  refine sum_bij' (fun V _ => shrink h V) (fun U _ => inflate h U) ?_ ?_ ?_ ?_ ?_
  · intro V hv
    obtain ⟨hp, ha⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(shrink_mem_planes h d V ha.le).mpr hp, active_shrink h V ha⟩
  · intro U hu
    obtain ⟨hp, ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(inflate_mem_planes h d U).mpr hp, (active_inflate h U).mpr ha⟩
  · exact fun V hv => inflate_shrink h V (mem_filter.mp hv).2.le
  · exact fun U _ => shrink_inflate h U
  · exact fun V hv => congrArg f (fair_shrink h V (mem_filter.mp hv).2.le).symm

/-- Group by the set of active labels. This also covers sizes larger than
the ambient dimension, when the binomial coefficient vanishes. -/
theorem sum_planes_active (m d s : ℕ) (f : ℝ → A) :
    (∑ V ∈ (planes m d).filter (fun V => (active V).card = s), f (fair V)) =
      m.choose s • ∑ U ∈ (planes s d).filter (fun U => active U = univ), f (fair U) := by
  let S := (planes m d).filter (fun V => (active V).card = s)
  let T := powersetCard s (univ : Finset (Fin m))
  have ht : ∀ V ∈ S, active V ∈ T :=
    fun V hv => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hv).2⟩
  have hc : T.card = m.choose s := by
    rw [show T = _ from rfl, card_powersetCard, card_fin]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← sum_const]
  refine sum_congr rfl fun I hi => ?_
  have h : I.card = s := (mem_powersetCard.mp hi).2
  have he : S.filter (fun V => active V = I) =
      (planes m d).filter (fun V => active V = I) := by
    ext V
    simp only [S, mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, ha⟩ => ⟨hp, ha⟩,
      fun ⟨hp, ha⟩ => ⟨⟨hp, by rw [ha, h]⟩, ha⟩⟩
  rw [he, sum_planes_fiber h]

theorem card_planes_active (m d s : ℕ) :
    ((planes m d).filter (fun V => (active V).card = s)).card =
      m.choose s * ((planes s d).filter (fun V => active V = univ)).card := by
  simpa using sum_planes_active m d s (fun _ => (1 : ℕ))

theorem sum_planes (m d : ℕ) (f : ℝ → A) :
    (∑ V ∈ planes m d, f (fair V)) =
      ∑ s ∈ range (m + 1), m.choose s •
        ∑ U ∈ (planes s d).filter (fun U => active U = univ), f (fair U) := by
  have ht : ∀ V ∈ planes m d, (active V).card ∈ range (m + 1) := by
    intro V _
    rw [mem_range, Nat.lt_succ_iff]
    simpa using card_le_univ (active V)
  rw [← sum_fiberwise_of_maps_to ht]
  exact sum_congr rfl fun s _ => sum_planes_active m d s f

/-- The defect-two sum on arbitrary ambient labels, expressed using only
fully active spaces on fixed label sets. -/
theorem plane_sum (m : ℕ) (f : ℝ → ℝ) :
    (∑ V ∈ planes m 2, f (fair V)) =
      ∑ s ∈ range (m + 1), (m.choose s : ℝ) * ∑ V ∈ fullPlanes s, f (fair V) := by
  simpa only [fullPlanes, nsmul_eq_mul] using sum_planes m 2 f

end FiniteMath.Boundary.Expansion.Sixth
end
