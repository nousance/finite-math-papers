module

public import Review.ExpansionProof.WindowMarkedDefs
public import Review.ExpansionProof.LiftGainPlace
public import Review.ExpansionProof.ExpansionClosure

@[expose] public section

/-!
# Placing marked extra spaces on a fixed set of labels

The active labels of a marked extension agree with those of its sign span.
Number each chosen set once and freely append the other coordinates.
This bijection preserves both the one-zero gain and the actual probability.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Core Correction Place
open scoped Classical

variable {m d s : ℕ} {B : Type*} [AddCommMonoid B]
variable {I : Finset (Fin m)} (h : I.card = s) (U : Space s)

/-- The fixed-label family consists of spaces active on all its labels. -/
theorem mem_markedAt_full :
    U ∈ markedAt s d s ↔
      U ∈ principal s d ∧ signSpan U ≠ U ∧ gain U = 2 ∧ active U = univ := by
  rw [mem_markedAt]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun he => eq_univ_of_card _ (by rwa [Fintype.card_fin]), fun he => by rw [he, card_fin]⟩

theorem markedAt_inflate :
    inflate h U ∈ markedAt m d s ∧ active (inflate h U) = I ↔ U ∈ markedAt s d s := by
  have hn (hf : cutoff d ≤ fair U) : (accepted U).Nonempty := by
    rw [← card_pos]
    have hp : 0 < (2 : ℕ)^s := by positivity
    have hh := cutoff_iff.mp hf
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hh
    exact hp.not_ge hh
  rw [mem_markedAt, mem_markedAt_full, mem_principal, mem_principal, defect_inflate,
    fair_inflate, gain_inflate]
  constructor
  · rintro ⟨⟨⟨hc, hd, hf⟩, hne, hg, -⟩, ha⟩
    have hc' := closed_shrink_grid h hc
    rw [shrink_inflate] at hc'
    exact ⟨⟨hc', hd, hf⟩, fun he => hne (by rw [span_inflate h U (hn hf), he]), hg,
      (active_inflate h U).mp ha⟩
  · rintro ⟨⟨hc, hd, hf⟩, hne, hg, ha⟩
    have ha' := (active_inflate h U).mpr ha
    refine ⟨⟨⟨closed_inflate_grid h hc (hn hf), hd, hf⟩, ?_, hg, by rw [ha', h]⟩, ha'⟩
    intro he
    rw [span_inflate h U (hn hf)] at he
    exact hne (by simpa only [shrink_inflate] using congrArg (shrink h) he)

/-- Transport any function unchanged by insertion of unrestricted labels. -/
theorem sum_markedAt_choose (m d s : ℕ) (f : Space m → B) (g : Space s → B)
    (hfg : ∀ {J : Finset (Fin m)} (h : J.card = s) (U : Space s), f (inflate h U) = g U) :
    (∑ V ∈ markedAt m d s, f V) = m.choose s • ∑ U ∈ markedAt s d s, g U := by
  let T := powersetCard s (univ : Finset (Fin m))
  have ht : ∀ V ∈ markedAt m d s, active V ∈ T :=
    fun _ hv => mem_powersetCard.mpr ⟨subset_univ _, (mem_markedAt.mp hv).2.2.2⟩
  have hc : T.card = m.choose s := by rw [show T = _ from rfl, card_powersetCard, card_fin]
  rw [← sum_fiberwise_of_maps_to ht, ← hc, ← sum_const]
  refine sum_congr rfl fun I hI => ?_
  have h : I.card = s := (mem_powersetCard.mp hI).2
  refine sum_bij' (fun V _ => shrink h V) (fun U _ => inflate h U) ?_ ?_ ?_ ?_ ?_
  · intro V hv
    obtain ⟨hw, ha⟩ := mem_filter.mp hv
    rw [← markedAt_inflate h, inflate_shrink h V ha.le]
    exact ⟨hw, ha⟩
  · exact fun U hu => mem_filter.mpr ((markedAt_inflate h U).mpr hu)
  · exact fun V hv => inflate_shrink h V (mem_filter.mp hv).2.le
  · exact fun U _ => shrink_inflate h U
  · intro V hv
    have he := hfg h (shrink h V)
    rw [inflate_shrink h V (mem_filter.mp hv).2.le] at he
    exact he

theorem card_markedAt_full (d s : ℕ) : (markedAt s d s).card = Marked.count d s := by
  have he : (copies s d).filter (fun W => (active W).card = s) =
      Partition.fullFamily s (d+1) := by
    ext W
    rw [mem_filter, Partition.fullFamily, mem_filter, Partition.family_succ]
    exact and_congr_right fun _ => ⟨fun h => eq_univ_of_card _ (by rwa [Fintype.card_fin]),
      fun h => by rw [h, card_fin]⟩
  have h := sum_parentsAt s d s (fun _ => (1 : ℕ))
  rw [he] at h
  simpa only [Marked.count, marked, sum_const, smul_eq_mul, mul_one] using h.symm

theorem card_markedAt (m d s : ℕ) :
    (markedAt m d s).card = m.choose s * Marked.count d s := by
  simpa only [sum_const, smul_eq_mul, mul_one, card_markedAt_full] using
    sum_markedAt_choose m d s (fun _ => (1 : ℕ)) (fun _ => 1) (fun _ _ => rfl)

theorem card_marked (m d s : ℕ) :
    (∑ W ∈ copies m d, ((marked W).filter fun V => (active V).card = s).card) =
      m.choose s * Marked.count d s := by
  simpa only [sum_const, smul_eq_mul, mul_one, card_markedAt] using
    sum_markedAt m d s (fun _ => (1 : ℕ))

theorem card_parentsAt (m d s : ℕ) :
    (∑ W ∈ (copies m d).filter (fun W => (active W).card = s), (marked W).card) =
      m.choose s * Marked.count d s := by
  simpa only [sum_const, smul_eq_mul, mul_one, card_markedAt] using
    sum_parentsAt m d s (fun _ => (1 : ℕ))

theorem power_markedAt (m d s n : ℕ) (ρ δ : ℝ) :
    (∑ V ∈ markedAt m d s, power n ρ δ V) =
      (m.choose s : ℝ) * ∑ U ∈ markedAt s d s, power n ρ δ U := by
  rw [← nsmul_eq_mul]
  exact sum_markedAt_choose m d s _ _ fun h U => congrArg (· ^ n)
    (actual_inflate h (pos_neg_sum ρ δ) U)

end FiniteMath.Boundary.Expansion.Window
end
