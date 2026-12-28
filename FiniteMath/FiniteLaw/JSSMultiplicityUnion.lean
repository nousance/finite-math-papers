module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite dominant-event assembly

This file proves weighted finite Bonferroni bounds. It does not assume a
rank-tail complement estimate and does not assert multiplicative corank
asymptotics. The independent inputs still needed for that application are
the enumerated zero/proportional events, their individual masses, their
pair-intersection bounds, and the probability outside their union.
-/

namespace JSS.Multiplicity

open Finset
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Finite weighted mass; normalization of the nonnegative weights is unnecessary. -/
def eventMass (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then w x else 0

/-- The union of a finite list of events. -/
def eventUnion (es : List (Ω → Prop)) (x : Ω) : Prop :=
  ∃ E ∈ es, E x

/-- Sum of the individual masses, before correcting repeated coverage. -/
def firstMoment (w : Ω → ℝ) (es : List (Ω → Prop)) : ℝ :=
  (es.map (eventMass w)).sum

/-- Sum over unordered pairs of distinct list positions. -/
def pairCharge (w : Ω → ℝ) : List (Ω → Prop) → ℝ
  | [] => 0
  | E :: es => (es.map (fun F => eventMass w (fun x => E x ∧ F x))).sum + pairCharge w es

theorem eventMass_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) :
    0 ≤ eventMass w E := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact hw x
  · exact le_rfl

theorem eventMass_union_add_inter (w : Ω → ℝ) (E F : Ω → Prop) :
    eventMass w (fun x => E x ∨ F x) + eventMass w (fun x => E x ∧ F x) =
      eventMass w E + eventMass w F := by
  simp only [eventMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF]

omit [Fintype Ω] in
theorem eventUnion_nil : eventUnion ([] : List (Ω → Prop)) = fun _ => False := by
  funext x
  simp [eventUnion]

omit [Fintype Ω] in
theorem eventUnion_cons (E : Ω → Prop) (es : List (Ω → Prop)) :
    eventUnion (E :: es) = fun x => E x ∨ eventUnion es x := by
  funext x
  simp [eventUnion]

theorem union_le_firstMoment {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (es : List (Ω → Prop)) : eventMass w (eventUnion es) ≤ firstMoment w es := by
  induction es with
  | nil => simp [eventUnion_nil, eventMass, firstMoment]
  | cons E es ih =>
    rw [eventUnion_cons]
    have hid := eventMass_union_add_inter w E (eventUnion es)
    have hn := eventMass_nonneg hw (fun x => E x ∧ eventUnion es x)
    simp only [firstMoment, List.map_cons, List.sum_cons] at ih ⊢
    linarith

theorem inter_union_le_sum {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (E : Ω → Prop) (es : List (Ω → Prop)) :
    eventMass w (fun x => E x ∧ eventUnion es x) ≤
      (es.map (fun F => eventMass w (fun x => E x ∧ F x))).sum := by
  have hU : (fun x => E x ∧ eventUnion es x) =
      eventUnion (es.map (fun F x => E x ∧ F x)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨hE, F, hF, hx⟩
      exact ⟨_, List.mem_map.mpr ⟨F, hF, rfl⟩, hE, hx⟩
    · rintro ⟨G, hG, hx⟩
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hG
      exact ⟨hx.1, F, hF, hx.2⟩
  rw [hU]
  simpa [firstMoment, List.map_map, Function.comp_def] using
    union_le_firstMoment hw (es.map (fun F x => E x ∧ F x))

/-- The two elementary Bonferroni bounds, with every pair counted once. -/
theorem union_bonferroni {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (es : List (Ω → Prop)) :
    firstMoment w es - pairCharge w es ≤ eventMass w (eventUnion es) ∧
      eventMass w (eventUnion es) ≤ firstMoment w es := by
  refine ⟨?_, union_le_firstMoment hw es⟩
  induction es with
  | nil => simp [firstMoment, pairCharge, eventUnion_nil, eventMass]
  | cons E es ih =>
    rw [eventUnion_cons]
    have hid := eventMass_union_add_inter w E (eventUnion es)
    have hi := inter_union_le_sum hw E es
    simp only [firstMoment, List.map_cons, List.sum_cons, pairCharge] at ih ⊢
    linarith

private theorem list_sum_le_const {α : Type*} (xs : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ (xs.length : ℝ) * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem firstMoment_append (w : Ω → ℝ) (es fs : List (Ω → Prop)) :
    firstMoment w (es ++ fs) = firstMoment w es + firstMoment w fs := by
  simp [firstMoment]

theorem firstMoment_uniform (w : Ω → ℝ) (es : List (Ω → Prop)) (c : ℝ)
    (hc : ∀ E ∈ es, eventMass w E = c) :
    firstMoment w es = (es.length : ℝ) * c := by
  induction es with
  | nil => simp [firstMoment]
  | cons E es ih =>
    have hE := hc E (by simp)
    have ht := ih (fun F hF => hc F (by simp [hF]))
    simp only [firstMoment, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ht ⊢
    rw [hE, ht]
    ring

/-- The proposed main term, retaining both contributions even when their
exponential bases agree. -/
def mainTerm (n k h : ℕ) (p₀ c : ℝ) : ℝ :=
  2 * (n.choose k : ℝ) * p₀ ^ (k * n) +
    2 * (h : ℝ) ^ k * (n.choose (k + 1) : ℝ) * c ^ n

/-- Exact counting of two already-enumerated event families. The hypotheses
record, rather than conceal, the enumeration and individual probability facts. -/
theorem firstMoment_mainTerm (w : Ω → ℝ) (zeros props : List (Ω → Prop))
    (n k h : ℕ) (p₀ c : ℝ)
    (hzlen : zeros.length = 2 * n.choose k)
    (hplen : props.length = 2 * h ^ k * n.choose (k + 1))
    (hz : ∀ E ∈ zeros, eventMass w E = p₀ ^ (k * n))
    (hp : ∀ E ∈ props, eventMass w E = c ^ n) :
    firstMoment w (zeros ++ props) = mainTerm n k h p₀ c := by
  rw [firstMoment_append, firstMoment_uniform w zeros _ hz,
    firstMoment_uniform w props _ hp, hzlen, hplen]
  simp only [mainTerm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]

/-- A uniform bound on distinct event intersections bounds the full pair charge.
`Nodup` is essential: it prevents a repeated event from evading the premise. -/
theorem pairCharge_le {w : Ω → ℝ} (es : List (Ω → Prop)) (hd : es.Nodup) (B : ℝ)
    (hb : ∀ E ∈ es, ∀ F ∈ es, E ≠ F → eventMass w (fun x => E x ∧ F x) ≤ B) :
    pairCharge w es ≤ (es.length.choose 2 : ℝ) * B := by
  induction es with
  | nil => simp [pairCharge]
  | cons E es ih =>
    have hnot := (List.nodup_cons.mp hd).1
    have htail := (List.nodup_cons.mp hd).2
    have hs := list_sum_le_const es (fun F => eventMass w (fun x => E x ∧ F x)) B
      (fun F hF => hb E (by simp) F (by simp [hF]) (by
        intro hEq
        exact hnot (hEq.symm ▸ hF)))
    have ht := ih htail (fun F hF G hG hFG =>
      hb F (by simp [hF]) G (by simp [hG]) hFG)
    simp only [pairCharge, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add]
    linarith

/-- Position-wise intersection bounds allow repeated null event predicates.
This is the version applicable when the zero atom is absent but the
canonical list still retains every zero-block label. -/
theorem pairCharge_le_of_pairwise {w : Ω → ℝ} (es : List (Ω → Prop)) (B : ℝ)
    (hb : es.Pairwise (fun E F => eventMass w (fun x => E x ∧ F x) ≤ B)) :
    pairCharge w es ≤ (es.length.choose 2 : ℝ) * B := by
  induction es with
  | nil => simp [pairCharge]
  | cons E es ih =>
    have hpair := List.pairwise_cons.mp hb
    have hs := list_sum_le_const es (fun F => eventMass w (fun x => E x ∧ F x)) B hpair.1
    have ht := ih hpair.2
    simp only [pairCharge, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add]
    linarith

/-- The probability outside the proposed dominant union is a genuinely separate
input. This finite inequality is the assembly step, not that complement estimate. -/
theorem tail_from_dominant_union {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (es : List (Ω → Prop)) (tail : ℝ) (R : ℝ)
    (hcontain : eventMass w (eventUnion es) ≤ tail)
    (hrest : tail - eventMass w (eventUnion es) ≤ R) :
    -pairCharge w es ≤ tail - firstMoment w es ∧
      tail - firstMoment w es ≤ R := by
  obtain ⟨hl, hu⟩ := union_bonferroni hw es
  constructor <;> linarith

/-- If an exact-deficiency mass is the tail minus a nonnegative next tail,
its only additional assembly error is the latter tail. -/
theorem exact_from_dominant_union {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (es : List (Ω → Prop)) (tail exact next R T : ℝ)
    (hsplit : tail = exact + next) (hnext : 0 ≤ next) (hnext_le : next ≤ T)
    (hcontain : eventMass w (eventUnion es) ≤ tail)
    (hrest : tail - eventMass w (eventUnion es) ≤ R) :
    -(pairCharge w es + T) ≤ exact - firstMoment w es ∧
      exact - firstMoment w es ≤ R := by
  obtain ⟨hl, hu⟩ := tail_from_dominant_union hw es tail R hcontain hrest
  constructor <;> linarith

end
end JSS.Multiplicity
