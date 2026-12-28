module

public import Review.ExpansionProof.LeadersDefs
public import Review.ExpansionProof.LiftCore
public import Review.ExpansionProof.LiftGainPlace
public import Review.ExpansionProof.ExpansionClosure

@[expose] public section

/-!
# Placement of sign-spanned families selected by support and gain

Restrict to the active labels before summing. The gain and the acceptance
probability under any normalized entry law are unchanged by adjoining
free coordinates. This gives the same placement factor for cardinalities
and for the actual probability sums.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Leaders

open Finset Core Place Correction
open scoped Classical

variable {B : Type*} [AddCommMonoid B] {m d s : ℕ}

/-- A fixed active size with any restriction on the one-zero gain. -/
def atSize (m d s : ℕ) (G : ℝ → Prop) : Finset (Space m) :=
  (spanned m d).filter fun V => (active V).card = s ∧ G (gain V)

theorem mem_atSize {G : ℝ → Prop} {V : Space m} :
    V ∈ atSize m d s G ↔ V ∈ spanned m d ∧ (active V).card = s ∧ G (gain V) := mem_filter

theorem mem_atSize_full {G : ℝ → Prop} {V : Space s} :
    V ∈ atSize s d s G ↔ V ∈ spanned s d ∧ active V = univ ∧ G (gain V) := by
  rw [mem_atSize]
  exact and_congr_right fun _ => and_congr_left' ⟨fun h => eq_univ_of_card _
    (by rwa [Fintype.card_fin]), fun h => by rw [h, card_fin]⟩

theorem sum_atSize (m d s : ℕ) (G : ℝ → Prop) (f : Space m → B) (g : Space s → B)
    (hfg : ∀ {I : Finset (Fin m)} (h : I.card = s) (U : Space s), f (inflate h U) = g U) :
    ∑ V ∈ atSize m d s G, f V = m.choose s • ∑ U ∈ atSize s d s G, g U := by
  let T := powersetCard s (univ : Finset (Fin m))
  have ht : ∀ V ∈ atSize m d s G, active V ∈ T :=
    fun _ hv => mem_powersetCard.mpr ⟨subset_univ _, (mem_atSize.mp hv).2.1⟩
  have hc : T.card = m.choose s := by rw [show T = _ from rfl, card_powersetCard, card_fin]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← sum_const]
  apply sum_congr rfl
  intro I hI
  have h : I.card = s := (mem_powersetCard.mp hI).2
  refine sum_bij' (fun V _ => shrink h V) (fun U _ => inflate h U) ?_ ?_ ?_ ?_ ?_
  · intro V hv
    obtain ⟨hw, ha⟩ := mem_filter.mp hv
    obtain ⟨hs, -, hg⟩ := mem_atSize.mp hw
    rw [mem_atSize_full, ← Lift.spanned_inflate h, inflate_shrink h V ha.le, gain_shrink h V ha.le]
    exact ⟨hs, active_shrink h V ha, hg⟩
  · intro U hu
    obtain ⟨hs, ha, hg⟩ := mem_atSize_full.mp hu
    have hi := (active_inflate h U).mpr ha
    exact mem_filter.mpr ⟨mem_atSize.mpr ⟨(Lift.spanned_inflate h U).mpr hs,
      by rw [hi, h], by rwa [gain_inflate]⟩, hi⟩
  · exact fun V hv => inflate_shrink h V (mem_filter.mp hv).2.le
  · exact fun U _ => shrink_inflate h U
  · intro V hv
    have he := hfg h (shrink h V)
    rw [inflate_shrink h V (mem_filter.mp hv).2.le] at he
    exact he

theorem card_atSize (m d s : ℕ) (G : ℝ → Prop) :
    (atSize m d s G).card = m.choose s * (atSize s d s G).card := by
  simpa using sum_atSize m d s G (fun _ => (1 : ℕ)) (fun _ => 1) (fun _ _ => rfl)

theorem large_eq (m d : ℕ) : large m d = atSize m d (2*d+4) (fun _ => True) := by
  ext V
  simp [mem_atSize]

theorem middle_eq (m d : ℕ) : middle m d = atSize m d (2*d+3) (· = 3/2) := by
  ext V
  rw [mem_middle, mem_atSize]

theorem sharp_eq (m : ℕ) : sharp m = atSize m 2 6 (· = 3/2) := by
  ext V
  rw [mem_sharp, mem_atSize]

theorem large_choose (m d : ℕ) :
    (large m d).card = m.choose (2*d+4) * (large (2*d+4) d).card := by
  rw [large_eq, large_eq, card_atSize]

theorem middle_choose (m d : ℕ) :
    (middle m d).card = m.choose (2*d+3) * (middle (2*d+3) d).card := by
  rw [middle_eq, middle_eq, card_atSize]

theorem sharp_choose (m : ℕ) :
    (sharp m).card = m.choose 6 * (sharp 6).card := by
  rw [sharp_eq, sharp_eq, card_atSize]

variable {r p b : ℝ} (hlaw : r+p+b = 1)
include hlaw

theorem sum_actual_atSize (m d s : ℕ) (G : ℝ → Prop) (f : ℝ → ℝ) :
    ∑ V ∈ atSize m d s G, f (actual r p b V) =
      (m.choose s : ℝ) * ∑ U ∈ atSize s d s G, f (actual r p b U) := by
  rw [← nsmul_eq_mul]
  exact sum_atSize m d s G _ _ fun h U => congrArg f (actual_inflate h hlaw U)

theorem sum_large (m d : ℕ) (f : ℝ → ℝ) :
    ∑ V ∈ large m d, f (actual r p b V) =
      (m.choose (2*d+4) : ℝ) * ∑ U ∈ large (2*d+4) d, f (actual r p b U) := by
  rw [large_eq, large_eq, sum_actual_atSize hlaw]

theorem sum_middle (m d : ℕ) (f : ℝ → ℝ) :
    ∑ V ∈ middle m d, f (actual r p b V) =
      (m.choose (2*d+3) : ℝ) * ∑ U ∈ middle (2*d+3) d, f (actual r p b U) := by
  rw [middle_eq, middle_eq, sum_actual_atSize hlaw]

theorem sum_sharp (m : ℕ) (f : ℝ → ℝ) :
    ∑ V ∈ sharp m, f (actual r p b V) =
      (m.choose 6 : ℝ) * ∑ U ∈ sharp 6, f (actual r p b U) := by
  rw [sharp_eq, sharp_eq, sum_actual_atSize hlaw]

end FiniteMath.Boundary.Expansion.Leaders
end
