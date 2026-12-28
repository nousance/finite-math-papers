module

public import Review.ExpansionProof.GainDefs

@[expose] public section

/-!
# Offsets forced by a single zero

A realization has an oriented slope ±1. In a varying block the offset
must be minus that slope, except in a width-one block whose sole low
endpoint vanishes. In that block the offset must be zero.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion Function
open scoped Classical

variable {m k : ℕ} {C : SignedCopy m k} {a : Word m} {i : Fin m}
    {t : ℝ} {v : Fin k → ℝ} {b : Fin k}

structure Realization (C : SignedCopy m k) (a : Word m) (i : Fin m)
    (t : ℝ) (v : Fin k → ℝ) : Prop where
  slope : t = 1 ∨ t = -1
  zero : v (C.block i) + t * ((a i).val : ℝ) = 0
  outer : ∀ j, j ≠ i → v (C.block j) + t * ((a j).val : ℝ) = 1 ∨
    v (C.block j) + t * ((a j).val : ℝ) = -1

namespace Realization

variable (h : C.Realization a i t v)

include h

theorem zero_iff (j : Fin m) : v (C.block j) + t * ((a j).val : ℝ) = 0 ↔ j = i := by
  constructor
  · intro he
    by_contra hn
    rcases h.outer j hn with h' | h' <;> linarith
  · rintro rfl
    exact h.zero

theorem ternary (j : Fin m) : v (C.block j) + t * ((a j).val : ℝ) = 0 ∨
    v (C.block j) + t * ((a j).val : ℝ) = 1 ∨ v (C.block j) + t * ((a j).val : ℝ) = -1 :=
  if hj : j = i then Or.inl ((h.zero_iff j).mpr hj) else Or.inr (h.outer j hj)

theorem offset_cases (ha : C.normalized a) (b : Fin k) :
    v b = 0 ∨ v b = 1 ∨ v b = -1 := by
  obtain ⟨j, hj, hz⟩ := ha b
  simpa only [hj, hz, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] using h.ternary j

theorem offset_zero (ha : C.normalized a) :
    v b = 0 ↔ b = C.block i ∧ a i = 0 := by
  constructor
  · intro he
    obtain ⟨j, hj, hz⟩ := ha b
    have hi := (h.zero_iff j).mp (by simp [hj, hz, he])
    subst j
    exact ⟨hj.symm, hz⟩
  · rintro ⟨rfl, hz⟩
    simpa [hz] using h.zero

theorem offset_varying (ha : C.normalized a) (hb : b ∈ C.varying a)
    (hn : ¬ (b = C.block i ∧ a i = 0)) : v b = -t := by
  have hv := (h.offset_cases ha b).resolve_left (mt (h.offset_zero ha).mp hn)
  obtain ⟨j, hj, hz⟩ := C.mem_varying.mp hb
  have he := h.ternary j
  rw [hj] at he
  generalize a j = z at he hz
  fin_cases z
  · contradiction
  all_goals
    rcases hv with hv | hv <;> rcases h.slope with ht | ht <;>
      norm_num [hv, ht] at he <;> norm_num [hv, ht]

theorem eligible (ha : C.nonbinary a) : i ∈ C.eligible a := by
  have h₁ (j) (hj : a j = 1) : j = i ∨ C.block j = C.block i ∧ a i = 0 := by
    by_cases h₀ : C.block j = C.block i ∧ a i = 0
    · exact Or.inr h₀
    have hv := h.offset_varying ha.1 (C.varying_of_ne (by rw [hj]; decide)) h₀
    exact Or.inl ((h.zero_iff j).mp (by simp [hv, hj]))
  apply C.mem_eligible.mpr
  by_cases hi : a i = 0
  · right
    refine ⟨hi, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · have hn : j ≠ i := by rintro rfl; simp [hi] at hj
      exact ⟨((h₁ j hj).resolve_left hn).1, hn⟩
    · have he := h.outer j hj.2
      rw [(h.offset_zero ha.1).mpr ⟨hj.1, hi⟩] at he
      generalize a j = z at he ⊢
      fin_cases z <;> rcases h.slope with ht | ht <;> norm_num [ht] at he <;> norm_num [ht]
  · left
    have hj (j) (hz : a j = 1) : j = i :=
      (h₁ j hz).resolve_right fun h' => hi h'.2
    obtain ⟨j, hz⟩ := ha.2.1
    have he : a i = 1 := hj j hz ▸ hz
    exact fun j => ⟨hj j, fun e => e.symm ▸ he⟩

end Realization

variable (C)

theorem forced_realization (ha : C.nonbinary a) (hi : i ∈ active C.space)
    {y : Fin m → Bool} (hy : y ∈ forcedZero (C.extend (C.direction a)) i) :
    ∃ (t : ℝ) (v : Fin k → ℝ), C.Realization a i t v ∧
      ∀ j, sign (C.orient j) * update (signs y) i 0 j =
        v (C.block j) + t * ((a j).val : ℝ) := by
  obtain ⟨t, v, hv⟩ := C.mem_extend_direction.mp (mem_forcedZero.mp hy)
  have hz : v (C.block i) + t * ((a i).val : ℝ) = 0 := by rw [← hv]; simp
  have ho (j : Fin m) (hj : j ≠ i) :
      v (C.block j) + t * ((a j).val : ℝ) = 1 ∨ v (C.block j) + t * ((a j).val : ℝ) = -1 := by
    rw [← hv, update_of_ne hj]
    change sign (C.orient j) * sign (y j) = 1 ∨ sign (C.orient j) * sign (y j) = -1
    rcases sign_cases (C.orient j) with h | h <;> rcases sign_cases (y j) with h' | h' <;>
      norm_num [h, h']
  have ht : t ≠ 0 := by
    obtain ⟨j, hj, hn⟩ := C.active_copy_iff.mp hi
    have hj' := ho j hn
    intro ht
    simp [ht] at hz
    simp [ht, hj, hz] at hj'
  refine ⟨t, v, ⟨(C.multiplier ha ?_ hv).resolve_left ht, hz, ho⟩, hv⟩
  intro j
  by_cases hj : j = i
  · simp [hj]
  · rw [update_of_ne hj]
    exact Or.inr (sign_cases (y j))

end FiniteMath.Boundary.Core.SignedCopy
end
