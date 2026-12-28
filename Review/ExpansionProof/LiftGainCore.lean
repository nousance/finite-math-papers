module

public import Review.ExpansionProof.LiftGainBase
public import Review.ExpansionProof.LiftSix
public import Review.ExpansionProof.SixLabelZero

@[expose] public section

/-!
# Exceptional gain of the five-label core

The six labelled core counts constrain the possible active sizes.
On the first row exactly one label permits a zero. Its contribution
survives placement precisely when its copy block is a singleton.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Core Finset Module Place
open scoped Classical

variable {m k s r : ℕ} {T : Space s}

theorem core_profile (ht : T ∈ cores s r) :
    (s = 5 ∧ r = 1) ∨ (s = 6 ∧ r = 2) ∨ (s = 7 ∧ r = 3) ∨
      (s = 8 ∧ r = 4) ∨ (s = 8 ∧ r = 2) ∨ (s = 8 ∧ r = 3) := by
  have h := card_pos.mpr (show (cores s r).Nonempty from ⟨T,ht⟩)
  rw [card_cores] at h
  simp only [rowCounts,row,Pi.add_apply] at h
  split_ifs at h <;> omega

theorem shrink_mem_cores {U : Space k} (hu : U ∈ distinct k r) :
    shrink (I := active U) rfl U ∈ cores (active U).card r := by
  rw [mem_cores_iff,← distinct_inflate (I := active U) rfl,inflate_shrink _ U le_rfl]
  exact ⟨hu,active_shrink rfl U rfl⟩

theorem active_distinct_le {U : Space k} (hu : U ∈ distinct k r) : (active U).card ≤ 8 := by
  have := core_profile (shrink_mem_cores hu)
  omega

theorem active_distinct_one {U : Space k} (hu : U ∈ distinct k 1) : (active U).card = 5 := by
  have := core_profile (shrink_mem_cores hu)
  omega

theorem cores_no_zero (ht : T ∈ cores s r) (hr : r ≠ 1) :
    ∀ i ∈ active T, forcedZero T i = ∅ := by
  obtain ⟨h,hd,hs,hc⟩ := mem_cores.mp ht
  have hp := core_profile ht
  by_cases hdim : finrank ℝ T = 4
  · exact cores_four_forcedZero ht hdim (by omega)
  exact fun i _ => h.forcedZero_empty hs hc (by omega) i

theorem gain_cores (ht : T ∈ cores s r) :
    gain T = if r = 1 then 3/2 else 0 := by
  split
  · rename_i he
    have hp := core_profile ht
    have h : s = 5 := by omega
    subst s r
    exact cores_five_gain ht
  · exact gain_eq_zero (cores_no_zero ht ‹_›)

theorem gain_distinct {U : Space k} (hu : U ∈ distinct k r) :
    gain U = if r = 1 then 3/2 else 0 := by
  simpa only [gain_shrink rfl U le_rfl] using gain_cores (shrink_mem_cores hu)

theorem gain_realize (q : Signing m k) (A : Labels k s) (T : Space s) :
    gain (realize q A T) =
      ∑ i ∈ active T, if labels (labels_card A) (.inl i) ∈ copied (system q)
        then 0 else ((forcedZero T i).card : ℝ) / (accepted T).card := by
  let U := inflate (labels_card A) T
  let B := copied (system q)
  have he : active U \ B = (active U).filter (fun j => j ∉ B) := by ext; simp
  rw [realize,gain_liftSpace,he,sum_filter]
  unfold U
  rw [sum_active_inflate]
  apply sum_congr rfl
  intro i _
  unfold B
  by_cases hi : labels (labels_card A) (.inl i) ∈ copied (system q)
  · simp [hi]
  · simp only [hi,not_false_eq_true,ite_true,ite_false,forcedZero_card_inflate,card_inflate,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_div_mul_right _ _ (by positivity)

theorem gain_realize_zero (q : Signing m k) (A : Labels k s) (ht : T ∈ cores s r)
    (hr : r ≠ 1) : gain (realize q A T) = 0 := by
  rw [gain_realize]
  exact sum_eq_zero fun i hi => by simp [cores_no_zero ht hr i hi]

theorem gain_realize_disjoint (q : Signing m k) (A : Labels k s) (ht : T ∈ cores s r)
    (ha : Disjoint A.val (copied (system q))) :
    gain (realize q A T) = if r = 1 then 3/2 else 0 := by
  rw [realize,gain_lift_of_disjoint _ _ (by rwa [realize_active_reps A ht]),
    gain_inflate,gain_cores ht]

theorem gain_realize_five (q : Signing m k) (A : Labels k 5) {T : Space 5}
    (ht : T ∈ cores 5 1) {i : Fin 5} (hi : (forcedZero T i).Nonempty) :
    gain (realize q A T) =
      if labels (labels_card A) (.inl i) ∈ copied (system q) then 0 else 3/2 := by
  obtain ⟨j,hj,hc,hz⟩ := cores_five_forcedZero ht
  have he : i = j := by
    by_contra hn
    exact hi.ne_empty (hz i ((mem_cores.mp ht).1.1 i) hn)
  subst j
  have hh := cores_five_gain ht
  rw [gain_eq_single hj hz] at hh
  rw [gain_realize,sum_eq_single_of_mem i hj (fun l hl hn => by simp [hz l hl hn]),hh]

theorem gain_realize_iff (q : Signing m k) (A : Labels k s) (ht : T ∈ cores s r) :
    gain (realize q A T) = 3/2 ↔ r = 1 ∧
      ∃ i, (forcedZero T i).Nonempty ∧ labels (labels_card A) (.inl i) ∉ copied (system q) := by
  by_cases hr : r = 1
  · have hs : s = 5 := by have := core_profile ht; omega
    subst s r
    obtain ⟨i,hi,hc,hz⟩ := cores_five_forcedZero ht
    have hn := card_pos.mp (show 0 < (forcedZero T i).card by omega)
    rw [gain_realize_five q A ht hn]
    constructor
    · intro h
      refine ⟨rfl,i,hn,fun ht' => ?_⟩
      norm_num [ht'] at h
    · rintro ⟨-,j,hj,hj'⟩
      have he : j = i := by
        by_contra h
        exact hj.ne_empty (hz j ((mem_cores.mp ht).1.1 j) h)
      subst j
      simp [hj']
  · rw [gain_realize_zero q A ht hr]
    norm_num [hr]

end FiniteMath.Boundary.Expansion.Lift
end
