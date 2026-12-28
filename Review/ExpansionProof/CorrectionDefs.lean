module

public import Review.ExpansionProof.CoreExpansion
public import Review.ExpansionProof.CoreIncidence
public import Review.ExpansionProof.ExpansionStatement

@[expose] public section

/-! # The families at half the maximal sign mass

All spaces are allowed column spaces. The parameter d is the principal
defect, so the copy systems used here have defect d + 1. Sets of spaces
retain the original labels and signs and require no chosen representatives.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Module Finset Core
open scoped Classical

variable {m d k : ℕ} {V W : Space m} {D : Bool}

def cutoff (d : ℕ) : ℝ := (1/2 : ℝ)^(d+1)

/-- Finite ambient set for the sign or ternary closure operation. -/
def pool (D : Bool) (m : ℕ) : Finset (Space m) :=
  letI := finiteClosed D (closed D (m := m)) (fun _ h => h)
  univ.image (Subtype.val (p := closed D (m := m)))

@[simp] theorem mem_pool : V ∈ pool D m ↔ closed D V := by
  let _ := finiteClosed D (closed D (m := m)) (fun _ h => h)
  unfold pool
  rw [mem_image]
  constructor
  · rintro ⟨W, -, rfl⟩
    exact W.property
  · exact fun h => ⟨⟨V, h⟩, mem_univ _, rfl⟩

theorem mem_sign_pool : V ∈ pool false m ↔ signSpan V = V := by
  rw [mem_pool, closed, gridSpan_sign]

/-- Strict terms to be subtracted before forming the remainder. -/
def strict (m d : ℕ) : Finset (Space m) :=
  (pool false m).filter (fun V => finrank ℝ V + d = m ∧ cutoff d < fair V)

theorem mem_strict :
    V ∈ strict m d ↔ signSpan V = V ∧ finrank ℝ V + d = m ∧ cutoff d < fair V := by
  rw [strict, mem_filter, mem_sign_pool]

/-- The sign-spanned boundary family, denoted by the signed lifts in §16. -/
def spanned (m d : ℕ) : Finset (Space m) :=
  (pool false m).filter (fun V => finrank ℝ V + d = m ∧ fair V = cutoff d)

theorem mem_spanned :
    V ∈ spanned m d ↔ signSpan V = V ∧ finrank ℝ V + d = m ∧ fair V = cutoff d := by
  rw [spanned, mem_filter, mem_sign_pool]

/-- Principal layer at the ternary cutoff, including the strict terms. -/
def principal (m d : ℕ) : Finset (Space m) :=
  (pool true m).filter (fun V => finrank ℝ V + d = m ∧ cutoff d ≤ fair V)

theorem mem_principal :
    V ∈ principal m d ↔ closed true V ∧ finrank ℝ V + d = m ∧ cutoff d ≤ fair V := by
  rw [principal, mem_filter, mem_pool]

/-- All signed copy systems of defect d + 1, counted as actual spaces. -/
def copies (m d : ℕ) : Finset (Space m) :=
  (pool false m).filter (fun W => finrank ℝ W + (d+1) = m ∧
    (accepted W).card = 2 ^ finrank ℝ W)

theorem mem_copies :
    W ∈ copies m d ↔ ∃ (k : ℕ) (C : SignedCopy m k), k + (d+1) = m ∧ C.space = W := by
  rw [copies, mem_filter, mem_sign_pool]
  constructor
  · rintro ⟨-, hd, hm⟩
    obtain ⟨C, hC⟩ := (maximal_iff W).mp hm
    exact ⟨_, C, hd, hC⟩
  · rintro ⟨k, C, hd, rfl⟩
    rw [C.dim, C.card]
    exact ⟨C.span_eq, hd, rfl⟩

/-- Number of sign-spanned one-dimensional extensions of W. -/
def r (W : Space m) : ℕ :=
  ((pool false m).filter (fun V => W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1)).card

theorem r_copy (C : SignedCopy m k) : r C.space = C.incident.card := by
  unfold r
  congr 1
  ext V
  rw [mem_filter, mem_sign_pool, C.dim, C.incident_iff_closed]
  tauto

/-- One-dimensional extensions closed on the full grid, with no new signs. -/
def extra (W : Space m) : Finset (Space m) :=
  (pool true m).filter (fun V =>
    W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 ∧ signSpan V ≠ V)

theorem mem_extra :
    V ∈ extra W ↔ W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 ∧
      closed true V ∧ signSpan V ≠ V := by
  rw [extra, mem_filter, mem_pool]
  tauto

theorem cutoff_iff :
    cutoff d ≤ fair V ↔ 2 ^ m ≤ (accepted V).card * 2 ^ (d+1) := by
  rw [cutoff, fair, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast

theorem fair_eq_iff :
    fair V = cutoff d ↔ (accepted V).card * 2 ^ (d+1) = 2 ^ m := by
  rw [fair, cutoff, div_pow, one_pow, div_eq_div_iff (by positivity) (by positivity), one_mul]
  norm_cast

theorem fair_eq_half (hd : finrank ℝ V + d = m) :
    fair V = cutoff d ↔ 2 * (accepted V).card = 2 ^ finrank ℝ V := by
  have he : (2 : ℕ)^m = 2^finrank ℝ V * 2^d := by rw [← pow_add, hd]
  rw [fair_eq_iff, he, pow_succ', ← mul_assoc, mul_comm (accepted V).card 2]
  exact mul_left_inj' (by positivity)

theorem mem_spanned_half :
    V ∈ spanned m d ↔ signSpan V = V ∧ finrank ℝ V + d = m ∧
      2 * (accepted V).card = 2 ^ finrank ℝ V := by
  rw [mem_spanned]
  exact and_congr_right fun _ => and_congr_right fair_eq_half

theorem defect_le (h : cutoff d ≤ fair V) : m ≤ finrank ℝ V + (d+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  exact (cutoff_iff.mp h).trans (Nat.mul_le_mul_right _ (Core.card_le V))

theorem fair_copies (h : W ∈ copies m d) : fair W = cutoff d := by
  obtain ⟨k, C, hd, rfl⟩ := mem_copies.mp h
  rw [fair_eq_iff, C.card, ← pow_add, hd]

end FiniteMath.Boundary.Expansion.Correction
end
