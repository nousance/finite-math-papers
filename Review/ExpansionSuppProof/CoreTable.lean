module

public import Review.ExpansionSuppProof.TwoRows

@[expose] public section

/-! # The table of cores -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction
open scoped Classical

/-- The rows of the table. The last one stands for t + 3 pairs. -/
inductive Row
  | empty
  | circuit (h : Fin 3)
  | apart
  | meeting
  | pairs (t : ℕ)

namespace Row

def rank : Row → ℕ
  | empty => 0
  | circuit _ => 1
  | apart => 2
  | meeting => 2
  | pairs t => t + 2

def size : Row → ℕ
  | empty => 0
  | circuit h => 2 * (h.val + 2)
  | apart => 8
  | meeting => 7
  | pairs t => 2 * (t + 3)

def mass : Row → ℝ
  | empty => 1
  | circuit h => ((2 * (h.val + 2)).choose (h.val + 2) : ℝ) / 2 ^ (2 * (h.val + 2) - 1)
  | apart => 9 / 16
  | meeting => 9 / 16
  | pairs t => 1 / 2 + 1 / 2 ^ (t + 3)

def number : Row → ℕ
  | empty => 1
  | circuit h => 2 ^ (2 * (h.val + 2) - 1)
  | apart => 35 * 2 ^ 6
  | meeting => 70 * 2 ^ 6
  | pairs t => (2 * (t + 3)).factorial / (2 ^ (t + 3) * (t + 3).factorial) * 2 ^ (2 * (t + 3) - 1)

theorem ext_rank_size {R Q : Row} (h1 : R.rank = Q.rank) (h2 : R.size = Q.size) : R = Q := by
  cases R <;> cases Q <;> simp only [rank, size] at h1 h2 <;> first
    | rfl
    | omega
    | (rename_i a b; congr 1; first | omega | (apply Fin.ext; omega))

end Row

variable {s r : ℕ}

theorem fair_count {V : Space s} (hd : finrank ℝ V + r = s) :
    2 ^ r * fair V = (accepted V).card / 2 ^ finrank ℝ V := by
  rw [fair]
  have h : (2 : ℝ) ^ s = 2 ^ finrank ℝ V * 2 ^ r := by rw [← pow_add, hd]
  rw [h]
  field_simp

theorem core_zero {V : Space s} (hV : V ∈ cores s 0) : s = 0 := by
  obtain ⟨hst, hr⟩ := (mem_cores_strict V).mp hV
  obtain ⟨hd, -⟩ := strict_iff.mp hst
  have ht : V = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_pi, Fintype.card_fin]
    omega)
  subst ht
  by_contra h
  have := hr.1 ⟨0, Nat.pos_of_ne_zero h⟩
  rw [mem_active] at this
  exact this Submodule.mem_top

theorem core_one {V : Space s} (hV : V ∈ cores s 1) :
    (s = 4 ∨ s = 6 ∨ s = 8) ∧ ∃ c, V = circuitSpace c := by
  obtain ⟨hst, hr⟩ := (mem_cores_strict V).mp hV
  obtain ⟨-, hd, hc⟩ := strict_iff_count.mp hst
  obtain ⟨P⟩ := exists_chart V
  exact circuit_of_single P hr hc (by rw [P.card_pivots]; omega)

/-- Two or more equations, apart from the two-circuit rows, are equal pair sums. -/
theorem core_pairs {V : Space s} (hV : V ∈ cores s r) (hr : 2 ≤ r) (h : r = 2 → s = 6) :
    ∃ f c, Matching f ∧ V = pairSpace f c := by
  obtain ⟨hst, hrd⟩ := (mem_cores_strict V).mp hV
  obtain ⟨-, hd, hc⟩ := strict_iff_count.mp hst
  by_cases h2 : r = 2
  · have h4 : finrank ℝ V = 4 := by have := h h2; omega
    obtain ⟨P⟩ : Nonempty (Chart V 4) := h4 ▸ exists_chart V
    rw [h4] at hc
    have hp : P.pivots.card = 2 := by rw [P.card_pivots]; omega
    obtain ⟨ht, a, b, hab, hh⟩ := P.strict_common_four hrd hc hp
    exact pairs_of_common P hrd hc (card_pos.mp (by omega)) ht hab hh
  · obtain ⟨P⟩ := exists_chart V
    have hp : P.pivots.card = r := by rw [P.card_pivots]; omega
    obtain ⟨a, b, hab, hh⟩ := P.strict_common hrd hc (by omega)
    exact pairs_of_common P hrd hc (card_pos.mp (by omega))
      (fun i hi => P.strict_triples hrd hc (by omega) hi) hab hh

theorem pairs_core {f : Fin s → Fin s} {c : Fin s → Bool} (hf : Matching f) (t : ℕ)
    (hs : s = 2 * (t + 3)) : pairSpace f c ∈ cores s (t + 2) := by
  have h := strict_pairSpace (b := c) hf hs (by omega)
  rw [show t + 3 - 1 = t + 2 by omega] at h
  exact (mem_cores_strict _).mpr ⟨h, reduced_pairSpace hf (by omega)⟩

theorem pairs_rank {f : Fin s → Fin s} {c : Fin s → Bool} (hf : Matching f) (hr : 2 ≤ r)
    (hV : pairSpace f c ∈ cores s r) : ∃ t, r = t + 2 ∧ s = 2 * (t + 3) := by
  obtain ⟨l, hs, e, he⟩ := matching_list hf
  obtain ⟨hd, -⟩ := strict_iff.mp ((mem_cores_strict _).mp hV).1
  have hl : 0 < l := by omega
  rw [finrank_pairSpace e he hl] at hd
  exact ⟨r - 2, by omega, by omega⟩

theorem mass_pairs {f : Fin s → Fin s} {c : Fin s → Bool} (hf : Matching f) (t : ℕ)
    (hs : s = 2 * (t + 3)) : 2 ^ (t + 2) * fair (pairSpace f c) = (Row.pairs t).mass := by
  obtain ⟨h1, h2⟩ := count_pairSpace (b := c) hf hs (by omega)
  rw [fair_count (by omega), h1, h2, Row.mass]
  push_cast
  field_simp
  ring

theorem mass_circuit (h : Fin 3) (c : Fin (2 * (h.val + 2)) → Bool) :
    2 ^ 1 * fair (circuitSpace c) = (Row.circuit h).mass := by
  have hd := finrank_circuitSpace (b := c) (by omega)
  rw [fair_count hd, accepted_circuitSpace, Row.mass,
    show finrank ℝ (circuitSpace c) = 2 * (h.val + 2) - 1 by omega]

/-- Every core lies in a row and has the fair mass of that row. -/
theorem core_row {V : Space s} (hV : V ∈ cores s r) :
    ∃ R : Row, R.size = s ∧ R.rank = r ∧ 2 ^ r * fair V = R.mass := by
  have hr : r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
  rcases hr with rfl | rfl | hr
  · obtain rfl := core_zero hV
    refine ⟨.empty, rfl, rfl, ?_⟩
    obtain ⟨hd, -⟩ := strict_iff.mp ((mem_cores_strict V).mp hV).1
    have ht : V = ⊤ := Subsingleton.elim _ _
    have h : (accepted V).card = 1 := by
      rw [accepted, filter_true_of_mem fun x _ => by rw [ht]; exact Submodule.mem_top]
      simp
    rw [fair, h, Row.mass]
    norm_num
  · obtain ⟨hs, c, rfl⟩ := core_one hV
    rcases hs with rfl | rfl | rfl
    · exact ⟨.circuit 0, rfl, rfl, mass_circuit 0 c⟩
    · exact ⟨.circuit 1, rfl, rfl, mass_circuit 1 c⟩
    · exact ⟨.circuit 2, rfl, rfl, mass_circuit 2 c⟩
  · by_cases h : r = 2 → s = 6
    · obtain ⟨f, c, hf, rfl⟩ := core_pairs hV hr h
      obtain ⟨t, rfl, hs⟩ := pairs_rank hf hr hV
      exact ⟨.pairs t, hs.symm, rfl, mass_pairs hf t hs⟩
    · push Not at h
      obtain ⟨rfl, hs⟩ := h
      obtain ⟨hs', hf⟩ := (cores_two hV).resolve_left hs
      rcases hs' with rfl | rfl
      · exact ⟨.meeting, rfl, rfl, by rw [hf, Row.mass]; norm_num⟩
      · exact ⟨.apart, rfl, rfl, by rw [hf, Row.mass]; norm_num⟩

theorem circuit_core (h : Fin 3) (c : Fin (2 * (h.val + 2)) → Bool) :
    circuitSpace c ∈ cores (2 * (h.val + 2)) 1 := by
  have hd := finrank_circuitSpace (b := c) (by omega)
  have hc : 2 ^ finrank ℝ (circuitSpace c) < 2 * (accepted (circuitSpace c)).card := by
    rw [accepted_circuitSpace, show finrank ℝ (circuitSpace c) = 2 * (h.val + 2) - 1 by omega]
    fin_cases h <;> decide
  exact (mem_cores_strict _).mpr ⟨strict_iff_count.mpr ⟨span_eq_of_strict hc, hd, hc⟩,
    reduced_circuitSpace (by omega)⟩

/-- The number U of each row. -/
theorem card_cores (R : Row) : (cores R.size R.rank).card = R.number := by
  cases R with
  | empty =>
    change (cores 0 0).card = 1
    rw [card_eq_one]
    refine ⟨⊤, ext fun V => ?_⟩
    rw [mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    rintro rfl
    refine (mem_cores_strict _).mpr ⟨strict_iff_count.mpr ⟨Subsingleton.elim _ _, by simp, ?_⟩,
      fun i => i.elim0, fun i => i.elim0⟩
    rw [accepted, filter_true_of_mem fun x _ => Submodule.mem_top]
    simp
  | circuit h =>
    change (cores (2 * (h.val + 2)) 1).card = 2 ^ (2 * (h.val + 2) - 1)
    rw [← card_circuitSpaces (by omega)]
    congr 1
    ext V
    rw [mem_image]
    constructor
    · intro hV
      obtain ⟨-, c, rfl⟩ := core_one hV
      exact ⟨c, mem_univ _, rfl⟩
    · rintro ⟨c, -, rfl⟩
      exact circuit_core h c
  | apart => exact card_two (Or.inr rfl)
  | meeting => exact card_two (Or.inl rfl)
  | pairs t =>
    change (cores (2 * (t + 3)) (t + 2)).card = _
    rw [Row.number, ← card_pairSpaces (by omega)]
    congr 1
    ext V
    rw [mem_image]
    constructor
    · intro hV
      obtain ⟨f, c, hf, rfl⟩ := core_pairs hV (by omega) (by omega)
      exact ⟨(f, c), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨f, c⟩, hp, rfl⟩
      exact pairs_core (mem_filter.mp (mem_product.mp hp).1).2 t rfl

/-- Outside the rows of the table there are no cores. -/
theorem cores_empty (h : ¬ ∃ R : Row, R.size = s ∧ R.rank = r) : cores s r = ∅ := by
  by_contra hne
  obtain ⟨V, hV⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨R, h1, h2, -⟩ := core_row hV
  exact h ⟨R, h1, h2⟩

theorem Row.size_le (R : Row) : R.size ≤ 2 * R.rank + 6 := by
  cases R with
  | circuit h => have := h.isLt; simp only [Row.size, Row.rank]; omega
  | _ => simp only [Row.size, Row.rank]; omega

end FiniteMath.Boundary.Expansion.Supp
end
