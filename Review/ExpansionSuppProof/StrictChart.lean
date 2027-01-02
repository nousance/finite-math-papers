module

public import Review.ExpansionSuppProof.Triples
public import Review.ExpansionProof.ReducedBasic
public import Review.ExpansionProof.ChartExchange

@[expose] public section

/-! # Pivot rows of a reduced space above half success -/

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function Overlap
open scoped Classical

variable {m k : ℕ} {V : Space m}

namespace Chart

variable (P : Chart V k) (hr : Reduced V) (hc : 2 ^ k < 2 * (accepted V).card)

include P hc in
theorem strict_spans : signSpan V = V := span_eq_of_strict (by rwa [P.dim])

include hc in
omit P in
theorem strict_ternary (Q : Chart V k) (i : Fin m) (j : Fin k) : ternary (coeff (Q.form i) j) :=
  Q.ternary_of_strict hc i j

include hc in
theorem strict_inputs : P.inputs.Nonempty := by
  rw [← card_pos, P.card_inputs]
  exact Nat.pos_of_ne_zero fun h => by
    rw [h] at hc
    exact absurd hc (Nat.not_lt_zero _)

include hc in
theorem strict_aligned {p : Fin m} (hp : p ∈ P.pivots) (q : Fin m) :
    Aligned (P.form p) (P.form q) := P.aligned hp q (strict_ternary hc)

include hr hc in
theorem strict_support {p q : Fin m} (hp : p ∈ P.pivots)
    (he : support (P.form p) = support (P.form q)) : p = q := by
  obtain ⟨b, hb⟩ := P.strict_aligned hc hp q
  have h (j : Fin k) : coeff (P.form q) j = sign b * coeff (P.form p) j := by
    by_cases hj : j ∈ support (P.form p)
    · exact hb j (mem_support.mp hj) (mem_support.mp (he ▸ hj))
    have hj' : j ∉ support (P.form q) := he ▸ hj
    simp only [mem_support, not_not] at hj hj'
    rw [hj, hj', mul_zero]
  have hf (x : Fin k → ℝ) : P.form q x = sign b * P.form p x := by
    rw [form_sum, form_sum (P.form p), mul_sum]
    apply sum_congr rfl
    intro j _
    change x j * coeff (P.form q) j = sign b * (x j * coeff (P.form p) j)
    rw [h, mul_left_comm]
  symm
  apply hr.2 q p
  refine ⟨b, fun x hx => ?_⟩
  simpa only [P.form_apply, LinearEquiv.symm_apply_apply] using hf (P.read ⟨x, hx⟩)

include hr hc in
theorem strict_lengths {p : Fin m} (hp : p ∈ P.pivots) : (support (P.form p)).card = 3 ∨
    (support (P.form p)).card = 5 ∨ (support (P.form p)).card = 7 := by
  have ho := odd (strict_ternary hc P p) ((P.strict_inputs hc).mono (P.subset_valid p))
  have h1 : (support (P.form p)).card ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := card_eq_one.mp h
    apply P.mem_pivots.mp hp j
    symm
    apply P.strict_support hr hc hp
    ext i
    simp [hj, P.coeff_idx, eq_comm]
  have h2 : (support (P.form p)).card < 9 := by
    by_contra! h
    have h3 := long (strict_ternary hc P p) h
    have h4 := card_le_card (P.subset_valid p)
    rw [P.card_inputs] at h4
    omega
  obtain ⟨t, ht⟩ := ho
  omega

include hc in
theorem strict_pair (p q : Fin m) : 2^k < 2 * (valid (P.form p) ∩ valid (P.form q)).card := by
  have h := card_le_card (subset_inter (P.subset_valid p) (P.subset_valid q))
  rw [P.card_inputs] at h
  omega

include hc in
theorem strict_three (p q t : Fin m) :
    2^k < 2 * (valid (P.form p) ∩ valid (P.form q) ∩ valid (P.form t)).card := by
  have h := card_le_card (subset_inter (subset_inter (P.subset_valid p) (P.subset_valid q))
    (P.subset_valid t))
  rw [P.card_inputs] at h
  omega

include hr hc in
/-- Three pivot rows are all triples. -/
theorem strict_triples (h3 : 3 ≤ P.pivots.card) {p : Fin m} (hp : p ∈ P.pivots) :
    (support (P.form p)).card = 3 := by
  obtain ⟨q, hq, hqp⟩ := exists_mem_ne (by omega : 1 < P.pivots.card) p
  have hne {q : Fin m} (hqp : q ≠ p) : support (P.form p) ≠ support (P.form q) :=
    fun h => hqp (P.strict_support hr hc hp h).symm
  rcases P.strict_lengths hr hc hp with h | h | h
  · exact h
  · exfalso
    have three {q : Fin m} (hq : q ∈ P.pivots) (hqp : q ≠ p) :
        (support (P.form q)).card = 3 := by
      rcases P.strict_lengths hr hc hq with h' | h' | h'
      · exact h'
      · have := (fives (strict_ternary hc P p) (strict_ternary hc P q)
          (P.strict_aligned hc hp q) h h' (hne hqp) (P.strict_pair hc p q).le).2
        have := P.strict_pair hc p q
        omega
      · have := seven_pair (strict_ternary hc P q) (strict_ternary hc P p)
          (P.strict_aligned hc hq p) h' (Or.inr (Or.inl h)) (hne hqp).symm
        have := P.strict_pair hc q p
        omega
    obtain ⟨t, ht, htn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p, q} : Finset (Fin m)).card < P.pivots.card from card_le_two.trans_lt (by omega))
    simp only [mem_insert, mem_singleton, not_or] at htn
    have := five_two (strict_ternary hc P p) (strict_ternary hc P q) (strict_ternary hc P t)
      h (three hq hqp) (three ht htn.1) (P.strict_aligned hc hp q) (P.strict_aligned hc hp t)
      (fun h => htn.2 (P.strict_support hr hc hq h).symm)
    have := P.strict_three hc p q t
    omega
  · exfalso
    have hl := P.strict_lengths hr hc hq
    have := seven_pair (strict_ternary hc P p) (strict_ternary hc P q)
      (P.strict_aligned hc hp q) h hl (hne hqp)
    have := P.strict_pair hc p q
    omega

include hr hc in
/-- Two triples with a common pair force that pair on every triple. -/
theorem strict_pair_all (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3) {p q : Fin m}
    (hp : p ∈ P.pivots) (hq : q ∈ P.pivots) (hpq : p ≠ q)
    (h2 : 2 ≤ (support (P.form p) ∩ support (P.form q)).card) :
    ∃ a b, a ≠ b ∧ ∀ i ∈ P.pivots, a ∈ support (P.form i) ∧ b ∈ support (P.form i) := by
  have h2' : (support (P.form p) ∩ support (P.form q)).card = 2 := by
    refine le_antisymm ?_ h2
    by_contra! h
    have h1 := eq_of_subset_of_card_le (inter_subset_left :
      support (P.form p) ∩ support (P.form q) ⊆ _) (by rw [ht p hp]; omega)
    have h3 := eq_of_subset_of_card_le (inter_subset_right :
      support (P.form p) ∩ support (P.form q) ⊆ _) (by rw [ht q hq]; omega)
    exact hpq (P.strict_support hr hc hp (h1.symm.trans h3))
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h2'
  have ha : a ∈ support (P.form p) ∩ support (P.form q) := by rw [he]; simp
  have hb : b ∈ support (P.form p) ∩ support (P.form q) := by rw [he]; simp
  have miss {i j : Fin k} (hij : i ≠ j) (hi : i ∈ support (P.form p) ∩ support (P.form q))
      (hj : j ∈ support (P.form p) ∩ support (P.form q)) {t : Fin m} (hT : t ∈ P.pivots) :
      j ∈ support (P.form t) := by
    by_contra hn
    have := three_missing (strict_ternary hc P p) (strict_ternary hc P q)
      (strict_ternary hc P t) (ht p hp) (ht q hq) (ht t hT) (P.strict_aligned hc hp q)
      hij hi hj h2' hn
    have := P.strict_three hc p q t
    omega
  exact ⟨a, b, hab, fun i hi => ⟨miss hab.symm hb ha hi, miss hab ha hb hi⟩⟩

include hr hc in
/-- Three or more rows share a pair of inputs. -/
theorem strict_common (h3 : 3 ≤ P.pivots.card) :
    ∃ a b, a ≠ b ∧ ∀ i ∈ P.pivots, a ∈ support (P.form i) ∧ b ∈ support (P.form i) := by
  have ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3 := fun i hi =>
    P.strict_triples hr hc h3 hi
  by_contra hno
  have hl {p q : Fin m} (hp : p ∈ P.pivots) (hq : q ∈ P.pivots) (hpq : p ≠ q) :
      (support (P.form p) ∩ support (P.form q)).card ≤ 1 := by
    by_contra! h
    exact hno (P.strict_pair_all hr hc ht hp hq hpq h)
  obtain ⟨p, q, t, hp, hq, hT, hpq, hpt, hqt⟩ := two_lt_card_iff.mp (by omega : 2 < P.pivots.card)
  have := three_loose (strict_ternary hc P p) (strict_ternary hc P q)
    (strict_ternary hc P t) (ht p hp) (ht q hq) (ht t hT) (P.strict_aligned hc hp q)
    (P.strict_aligned hc hp t) (P.strict_aligned hc hq t) (hl hp hq hpq) (hl hp hT hpt)
    (hl hq hT hqt)
  have := P.strict_three hc p q t
  omega

include hr in
/-- Two rows on four free inputs share a pair as well. -/
theorem strict_common_four (P : Chart V 4) (hc : 2 ^ 4 < 2 * (accepted V).card)
    (h2 : P.pivots.card = 2) :
    (∀ i ∈ P.pivots, (support (P.form i)).card = 3) ∧
    ∃ a b, a ≠ b ∧ ∀ i ∈ P.pivots, a ∈ support (P.form i) ∧ b ∈ support (P.form i) := by
  have ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3 := fun i hi => by
    have h := card_le_univ (support (P.form i))
    rw [Fintype.card_fin] at h
    have := P.strict_lengths hr hc hi
    omega
  obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp h2
  have hp : p ∈ P.pivots := by rw [he]; simp
  have hq : q ∈ P.pivots := by rw [he]; simp
  refine ⟨ht, P.strict_pair_all hr hc ht hp hq hpq ?_⟩
  have h := card_union_add_card_inter (support (P.form p)) (support (P.form q))
  have h' := card_le_univ (support (P.form p) ∪ support (P.form q))
  rw [Fintype.card_fin] at h'
  rw [ht p hp, ht q hq] at h
  omega

end Chart
end FiniteMath.Boundary.Core
end
