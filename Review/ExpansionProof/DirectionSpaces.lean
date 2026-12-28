module

public import Review.ExpansionProof.DirectionLinear
public import Review.ExpansionProof.ExpansionWitness

@[expose] public section

/-! # The sign span, active labels and fair mass of a new ternary direction -/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Module Finset
open Expansion (active fair closed gridSpan wordVec)
open scoped Classical

variable {m k d : ℕ} (C : SignedCopy m k) {a : Word m} {V : Space m}

theorem direction_ternary (a : Word m) (i : Fin m) :
    C.direction a i = 0 ∨ C.direction a i = 1 ∨ C.direction a i = -1 := by
  unfold direction
  generalize a i = z
  rcases sign_cases (C.orient i) with h | h <;> fin_cases z <;> norm_num [h]

theorem direction_word (a : Word m) : ∃ y, wordVec y = C.direction a := by
  have he (i) : ∃ z : Fin 3, (letter z : ℝ) = C.direction a i := by
    rcases C.direction_ternary a i with h | h | h
    · exact ⟨0, by norm_num [letter, h]⟩
    · exact ⟨1, by norm_num [letter, h]⟩
    · exact ⟨2, by norm_num [letter, h]⟩
  choose y hy using he
  exact ⟨y, funext hy⟩

theorem direction_closed (a : Word m) : closed true (C.extend (C.direction a)) := by
  refine le_antisymm (Expansion.gridSpan_le _ _) (C.extend_le.mpr ⟨?_, ?_⟩)
  · exact (C.span_eq.ge.trans (signSpan_mono (C.le_extend _))).trans
      (Expansion.signSpan_le_grid _ _)
  · obtain ⟨y, hy⟩ := C.direction_word a
    exact Submodule.subset_span ⟨y, ⟨Or.inl rfl, hy.symm ▸ C.mem_extend _⟩, hy⟩

theorem direction_span (ha : C.nonbinary a) :
    signSpan (C.extend (C.direction a)) = C.space := by
  rw [signSpan, C.direction_accepted ha]
  exact C.span_eq

theorem direction_active (ha : C.nonbinary a) :
    active (C.extend (C.direction a)) = active C.space := by
  let y := C.duplicate (fun _ => true)
  have he : wordVec (asWord y) = signs y := asWord_value y
  have hy : signs y ∈ C.space := by
    rw [show y = _ from rfl, C.signs_duplicate]
    exact ⟨_, rfl⟩
  have h := Expansion.active_gridSpan (Expansion.grid_asWord false y)
    (show wordVec (asWord y) ∈ C.extend (C.direction a) from he.symm ▸ C.le_extend _ hy)
  rw [Expansion.gridSpan_sign, C.direction_span ha] at h
  exact h.symm

theorem extra_span (h : V ∈ C.extra) : signSpan V = C.space := by
  obtain ⟨a, ha, rfl⟩ := C.mem_extra.mp h
  exact C.direction_span ha

theorem extra_accepted (h : V ∈ C.extra) : accepted V = accepted C.space := by
  rw [← C.extra_span h, accepted_signSpan]

theorem extra_active (h : V ∈ C.extra) : active V = active C.space := by
  obtain ⟨a, ha, rfl⟩ := C.mem_extra.mp h
  exact C.direction_active ha

theorem extra_fair (h : V ∈ C.extra) : fair V = fair C.space := by
  rw [fair, fair, C.extra_accepted h]

theorem extra_mass (h : V ∈ C.extra) (hd : k + (d+1) = m) :
    fair V = (1/2 : ℝ)^(d+1) := by
  rw [C.extra_fair h, fair, C.card, ← hd, pow_add, Nat.cast_pow, Nat.cast_ofNat,
    div_pow, one_pow]
  field_simp

theorem extra_unique {k' : ℕ} (B : SignedCopy m k') (h : V ∈ C.extra) (h' : V ∈ B.extra) :
    C.space = B.space :=
  (C.extra_span h).symm.trans (B.extra_span h')

private theorem signSpan_of_scaled_binary (a : Word m) {r : ℝ} (hr : r ≠ 0)
    (h : ∀ i, r * ((a i).val : ℝ) - 1 = 1 ∨ r * ((a i).val : ℝ) - 1 = -1) :
    signSpan (C.extend (C.direction a)) = C.extend (C.direction a) := by
  let U := C.extend (C.direction a)
  have hl : C.space ≤ signSpan U := C.span_eq.ge.trans (signSpan_mono (C.le_extend _))
  have hs : C.lift (fun _ => r-1) ∈ C.space := ⟨_, rfl⟩
  let y := r • C.direction a + C.lift (fun _ => r-1)
  have hv : y ∈ U := U.add_mem (U.smul_mem r (C.mem_extend _)) (C.le_extend _ hs)
  have hy (i : Fin m) : y i = 1 ∨ y i = -1 := by
    have he : y i = sign (C.orient i) * (r * ((a i).val : ℝ) - 1) := by
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, direction, lift_apply]
      ring
    rw [he]
    rcases h i with h' | h' <;> rcases sign_cases (C.orient i) with e | e <;> norm_num [h', e]
  let b := fun i => decide (y i = 1)
  have he : signs b = y := by
    funext i
    rcases hy i with h' | h' <;>
      norm_num [signs, b, h', sign, FiniteMath.Review.ExpansionGeometry.sign]
  have hm : y ∈ signSpan U := Submodule.subset_span ⟨b, mem_accepted.mpr (he.symm ▸ hv), he⟩
  refine le_antisymm (signSpan_le _) (C.extend_le.mpr ⟨hl, ?_⟩)
  apply ((signSpan U).smul_mem_iff hr).mp
  simpa [y] using (signSpan U).sub_mem hm (hl hs)

/-- With zero in every block, a missing digit 1 or 2 gives a sign direction.
This also treats the zero code. -/
theorem nonbinary_of_not_spanned (ha : C.normalized a)
    (hs : signSpan (C.extend (C.direction a)) ≠ C.extend (C.direction a)) : C.nonbinary a := by
  refine ⟨ha, ?_, ?_⟩
  · by_contra! h
    apply hs
    apply C.signSpan_of_scaled_binary a (r := 1) one_ne_zero
    intro i
    have hi := h i
    generalize a i = z at hi ⊢
    fin_cases z <;> norm_num at *
  · by_contra! h
    apply hs
    apply C.signSpan_of_scaled_binary a (r := 2) (by norm_num)
    intro i
    have hi := h i
    generalize a i = z at hi ⊢
    fin_cases z <;> norm_num at *

end FiniteMath.Boundary.Core.SignedCopy
end
