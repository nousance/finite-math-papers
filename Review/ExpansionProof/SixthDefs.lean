module

public import Review.ExpansionProof.CoreExpansion
public import Review.ExpansionProof.CoreIncidence
public import Review.ExpansionProof.ExpansionStatement

@[expose] public section

/-! # The sign-closed spaces at the corank-two cutoff

An element of `planes m d` is the allowed space on m coordinates for a
d-dimensional relation space. The dimension is exact, unlike `Witness`.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset
open scoped Classical

variable {m d k : ℕ} {V U : Core.Space m}

/-- The exact-defect slice of the finite list, in allowed-space coordinates. -/
def planes (m d : ℕ) : Finset (Core.Space m) :=
  (univ.image (space (D := false) (B := 1/8) (m := m) (k := d))).filter
    (fun V => finrank ℝ V + d = m)

@[simp] theorem mem_planes :
    V ∈ planes m d ↔ closed false V ∧ finrank ℝ V + d = m ∧ 1/8 ≤ fair V := by
  rw [planes, mem_filter]
  constructor
  · rintro ⟨h, hd⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp h
    exact ⟨(space_listed i).1, hd, (space_listed i).2.2⟩
  · rintro ⟨hc, hd, hf⟩
    exact ⟨mem_image.mpr ⟨OrderDual.toDual ⟨V, hc, hd.le, hf⟩, mem_univ _, rfl⟩, hd⟩

/-- Defect two, with no inactive coordinates. -/
def fullPlanes (m : ℕ) : Finset (Core.Space m) :=
  (planes m 2).filter (fun V => active V = univ)

@[simp] theorem mem_fullPlanes :
    V ∈ fullPlanes m ↔ V ∈ planes m 2 ∧ active V = univ := mem_filter

/-- The number of closed two-dimensional relation spaces below V. -/
def predCount (V : Core.Space m) : ℕ :=
  ((planes m 2).filter (fun U => V ≤ U)).card

theorem closed_sign : closed false V ↔ Core.signSpan V = V := by
  rw [closed, gridSpan_sign]

theorem cutoff_iff :
    1/8 ≤ fair V ↔ 2 ^ m ≤ (Core.accepted V).card * 8 := by
  rw [fair, div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
  norm_cast

theorem defect_le (h : 1/8 ≤ fair V) : m ≤ finrank ℝ V + 3 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  exact (cutoff_iff.mp h).trans (Nat.mul_le_mul_right 8 (Core.card_le V))

theorem fair_copy (C : Core.SignedCopy m k) (h : k + 3 = m) :
    fair C.space = 1/8 := by
  rw [fair, C.card, ← h, pow_add]
  push_cast
  field_simp
  ring

theorem mem_three_iff :
    V ∈ planes m 3 ↔ ∃ (k : ℕ) (C : Core.SignedCopy m k), k + 3 = m ∧ C.space = V := by
  rw [mem_planes]
  constructor
  · rintro ⟨-, hd, hf⟩
    have he := cutoff_iff.mp hf
    conv at he => lhs; rw [← hd, pow_add]
    have h : (Core.accepted V).card = 2 ^ finrank ℝ V :=
      le_antisymm (Core.card_le V) (by norm_num at he; omega)
    obtain ⟨C, hC⟩ := (Core.maximal_iff V).mp h
    exact ⟨_, C, hd, hC⟩
  · rintro ⟨k, C, h, rfl⟩
    exact ⟨closed_sign.mpr C.span_eq, by rw [C.dim, h], (fair_copy C h).ge⟩

theorem fair_three (h : V ∈ planes m 3) : fair V = 1/8 := by
  obtain ⟨k, C, hd, rfl⟩ := mem_three_iff.mp h
  exact fair_copy C hd

theorem pred_copy (C : Core.SignedCopy m k) (h : k + 3 = m) :
    (planes m 2).filter (fun U => C.space ≤ U) = C.incident := by
  ext U
  rw [mem_filter, mem_planes, closed_sign, C.incident_iff_closed]
  constructor
  · rintro ⟨⟨hc, hd, -⟩, hl⟩
    exact ⟨hl, by omega, hc⟩
  · rintro ⟨hl, hd, hc⟩
    refine ⟨⟨hc, by omega, (fair_copy C h).ge.trans ?_⟩, hl⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (Core.accepted_mono hl))) (by positivity)

theorem predCount_copy (C : Core.SignedCopy m k) (h : k + 3 = m) :
    predCount C.space = C.incident.card := by
  rw [predCount, pred_copy C h]

theorem predCount_formula (C : Core.SignedCopy m k) (h : k + 3 = m) :
    2 * predCount C.space + 1 = ∏ j, (2 ^ C.size j - 1) := by
  rw [predCount_copy C h, C.card_incident]

end FiniteMath.Boundary.Expansion.Sixth
end
