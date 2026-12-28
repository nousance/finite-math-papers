module

public import Review.ExpansionProof.GainOffsets

@[expose] public section

/-!
# Coordinates of a one-zero word

For an eligible position the free choices are the ignored bit at that
position, the multiplier sign, and one sign for every constant block.
The offsets of the varying blocks are then forced.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Function Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) {a : Word m} {i : Fin m}

abbrev ZeroChoices (a : Word m) := Bool × Bool × (↥(C.freeBlocks a) → Bool)

def zeroOffset (a : Word m) (i : Fin m) (p : C.ZeroChoices a) (b : Fin k) : ℝ :=
  if h : b ∈ C.freeBlocks a then sign (p.2.2 ⟨b, h⟩)
  else if b = C.block i ∧ a i = 0 then 0 else -sign p.2.1

private theorem sign_witness {x : ℝ} (hx : x = 1 ∨ x = -1) : ∃ s : Bool, sign s = x := by
  rcases hx with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

theorem zeroOffset_realizes (ha : C.nonbinary a) (hi : i ∈ C.eligible a) (p : C.ZeroChoices a) :
    C.Realization a i (sign p.2.1) (C.zeroOffset a i p) := by
  have hvar : C.block i ∉ C.freeBlocks a :=
    fun h => mem_compl.mp h (C.varying_of_eligible ha hi)
  refine ⟨sign_cases _, ?_, fun j hj => ?_⟩
  · unfold zeroOffset
    rw [dite_eq_right hvar]
    rcases C.mem_eligible.mp hi with h | h
    · simp [(h i).mpr rfl]
    · simp [h.1]
  · unfold zeroOffset
    by_cases hb : C.block j ∈ C.freeBlocks a
    · rw [dite_eq_left hb, (C.mem_freeBlocks.mp hb) j rfl]
      simpa using sign_cases (p.2.2 ⟨_, hb⟩)
    rw [dite_eq_right hb]
    by_cases hz : C.block j = C.block i ∧ a i = 0
    · have ha₁ : a j = 1 := by
        rcases C.mem_eligible.mp hi with h | h
        · have he := (h i).mpr rfl
          simp [hz.2] at he
        · exact (h.2 j).mpr ⟨hz.1, hj⟩
      rw [ite_eq_left hz, ha₁]
      simpa using sign_cases p.2.1
    · have ha₁ : a j ≠ 1 := by
        intro he
        rcases C.mem_eligible.mp hi with h | h
        · exact hj ((h j).mp he)
        · exact hz ⟨((h.2 j).mp he).1, h.1⟩
      rw [ite_eq_right hz]
      generalize a j = z at ha₁ ⊢
      fin_cases z
      · rcases sign_cases p.2.1 with hs | hs <;> norm_num [hs]
      · contradiction
      · rcases sign_cases p.2.1 with hs | hs <;> norm_num [hs]

def Encodes (a : Word m) (i : Fin m) (p : C.ZeroChoices a) (y : Fin m → Bool) : Prop :=
  y i = p.1 ∧ ∀ j, sign (C.orient j) * update (signs y) i 0 j =
    C.zeroOffset a i p (C.block j) + sign p.2.1 * ((a j).val : ℝ)

theorem encode_exists (ha : C.nonbinary a) (hi : i ∈ C.eligible a) (p : C.ZeroChoices a) :
    ∃ y, C.Encodes a i p y := by
  have hr := C.zeroOffset_realizes ha hi p
  have he (j : Fin m) : ∃ s : Bool, j ≠ i →
      sign (C.orient j) * sign s = C.zeroOffset a i p (C.block j) +
        sign p.2.1 * ((a j).val : ℝ) := by
    by_cases hj : j = i
    · exact ⟨true, fun hn => (hn hj).elim⟩
    let z := C.zeroOffset a i p (C.block j) + sign p.2.1 * ((a j).val : ℝ)
    have hz : sign (C.orient j) * z = 1 ∨ sign (C.orient j) * z = -1 := by
      have ht : z = 1 ∨ z = -1 := hr.outer j hj
      rcases ht with ht | ht <;> rcases sign_cases (C.orient j) with h | h <;> norm_num [h, ht]
    obtain ⟨s, hs⟩ := sign_witness hz
    exact ⟨s, fun _ => by rw [hs, C.orient_twice]⟩
  choose f hf using he
  refine ⟨update f i p.1, update_self _ _ _, fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj, update_self, mul_zero]
    exact hr.zero.symm
  · rw [update_of_ne hj, signs, comp_apply, update_of_ne hj]
    exact hf j hj

theorem encode_of_forced (ha : C.nonbinary a) (hi : i ∈ active C.space)
    {y : Fin m → Bool} (hy : y ∈ forcedZero (C.extend (C.direction a)) i) :
    ∃ p, C.Encodes a i p y := by
  obtain ⟨t, v, hr, hv⟩ := C.forced_realization ha hi hy
  obtain ⟨s, hs⟩ := sign_witness hr.slope
  have ht : C.block i ∈ C.varying a := C.varying_of_eligible ha (hr.eligible ha)
  have he (b : ↥(C.freeBlocks a)) : ∃ z, sign z = v b.val := by
    apply sign_witness
    refine (hr.offset_cases ha.1 _).resolve_left ?_
    intro hz
    have hb := ((hr.offset_zero ha.1).mp hz).1
    exact mem_compl.mp b.property (hb.symm ▸ ht)
  choose f hf using he
  let p : C.ZeroChoices a := (y i, s, f)
  have hoff : C.zeroOffset a i p = v := by
    funext b
    unfold zeroOffset
    by_cases hb : b ∈ C.freeBlocks a
    · rw [dite_eq_left hb]
      exact hf ⟨b, hb⟩
    rw [dite_eq_right hb]
    by_cases hz : b = C.block i ∧ a i = 0
    · rw [ite_eq_left hz, (hr.offset_zero ha.1).mpr hz]
    · rw [ite_eq_right hz, hr.offset_varying ha.1 (not_not.mp (mt mem_compl.mpr hb)) hz]
      exact congrArg Neg.neg hs
  refine ⟨p, rfl, fun j => ?_⟩
  rw [hv, hoff, show sign p.2.1 = t from hs]

end FiniteMath.Boundary.Core.SignedCopy
end
