module

public import FiniteMath.Corank.Events

@[expose] public section

/-!
# Excessive row concentration on a quiet graph

For a fixed ordering, pass to the first subgroup whose normalized row
probability crosses the threshold. At the crossing, the row probability
also has an upper bound. This permits a union bound over the rare graphs
counted by the three-block estimate.
-/

noncomputable section
namespace Regime
open GraphLaw
open scoped DyadicDual Classical

variable {n k : ℕ} {δ τ : ℝ} (p : Regime n k δ τ)

/-- Both sides of the crossing window are imposed on the same graph. -/
private def crossing (E : p.Layout) (W : SignRank.Square n) (P : AddSubgroup p.Host) : Prop :=
  ∃ v : Graph P p.a p.m,
    (quiet v (1 / 2 ^ p.r) ∧ 1 + δ / 2 < Nat.card P * π (output E P v)) ∧
    Nat.card P * π (output E P v) ≤ 2 * (1 + δ / 2) ∧ annihilates (output E P v) W

/-- Apply the index-two argument inside the particular graph supplied by
the heavy event. Mapping back to the pivot group preserves cardinality. -/
private theorem heavy_crossing (E : p.Layout) (W : SignRank.Square n) (hw : p.heavy E W) :
    ∃ P, p.crossing E W P := by
  obtain ⟨P, v, hq, hp, ha⟩ := hw
  have incl (H : AddSubgroup P) : H.map P.subtype ≤ P := AddSubgroup.map_subtype_le H
  let row (H : AddSubgroup P) :=
    π (output E (H.map P.subtype) (restrict (incl H) v))
  have anti : Antitone row := by
    intro H K h
    exact π_restrict E (AddSubgroup.map_mono (f := P.subtype) h) (restrict (incl K) v)
  have start : row ⊥ ≤ 1 + δ / 2 :=
    (π_le_one _).trans (by linarith [p.hδ])
  have finish : 1 + δ / 2 < (Nat.card (⊤ : AddSubgroup P) : ℝ) * row ⊤ := by
    rw [AddSubgroup.card_top]
    exact hp.trans_le (mul_le_mul_of_nonneg_left
      (π_restrict E (incl ⊤) v) (Nat.cast_nonneg _))
  obtain ⟨H, lo, hi⟩ := Witness.first_crossing
    (fun x : P => ⟨p.J, DyadicDual.subgroup_killed P x⟩) row anti _ start finish
  refine ⟨H.map P.subtype, restrict (incl H) v,
    ⟨quiet_restrict (incl H) hq, ?_⟩, ?_, ?_⟩
  · rw [AddSubgroup.card_map_of_injective P.subtype_injective]
    exact lo
  · rw [AddSubgroup.card_map_of_injective P.subtype_injective]
    exact hi
  · rw [output_restrict]
    exact fun i => legal_map (DyadicDual.restrict (incl H)) (ha i)

/-- The three-block estimate limits the fraction of eligible graphs for
one subgroup. The upper threshold then bounds the cost of all rows. -/
private theorem crossing_prob (E : p.Layout) (P : AddSubgroup p.Host) :
    Smooth.pr (fun W => p.crossing E W P) ≤
      1 / (2 : ℝ) ^ (20 * (n * k)) * (2 * (1 + δ / 2)) ^ n := by
  have card : Nat.card P ≤ 2 ^ (p.J * k) :=
    (Nat.card_le_card_of_injective P.subtype P.subtype_injective).trans_eq
      (DyadicSubgroups.card_ambient p.J k)
  have hg : 2 ^ (4 * p.m) * Nat.card P ≤ 2 ^ n := by
    refine (Nat.mul_le_mul_left _ card).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right zero_lt_two p.hcut
  have tail := concentration_small_corank E P p.hε p.hk p.hq hg p.hsmall
  rw [show 2 * (δ / 4) = δ / 2 by ring] at tail
  have hδ := p.hδ
  rw [← prob_eq_pr]
  refine (fixed_union E P _ tail (B := 2 * (1 + δ / 2)) (by positivity)).trans ?_
  apply div_le_self (by positivity)
  exact one_le_pow₀ (by exact_mod_cast (Nat.card_pos (α := P) : 1 ≤ Nat.card P))

/-- The tail pays for the subgroup count, the factor two per row at
the crossing, and the target exponent. -/
private theorem crossing_cost :
    (2 : ℝ) ^ (p.J * k * k) *
      (1 / (2 : ℝ) ^ (20 * (n * k)) * (2 * (1 + δ / 2)) ^ n) ≤ p.cost := by
  have hδ := p.hδ
  have hj : p.J * k ≤ n := (Nat.le_add_left _ _).trans p.hcut
  have hjk := Nat.mul_le_mul_right k hj
  have hn := Nat.le_mul_of_pos_right n p.hk
  have he : p.J * k * k + n + p.J * k * k ≤ 20 * (n * k) := by omega
  calc
    _ = (2 : ℝ) ^ (p.J * k * k + n) * (1 + δ / 2) ^ n / 2 ^ (20 * (n * k)) := by
      rw [one_div_mul_eq_div, ← mul_div_assoc, mul_pow, pow_add,
        mul_assoc ((2 : ℝ) ^ (p.J * k * k))]
    _ ≤ (1 + δ / 2) ^ n / (2 : ℝ) ^ (p.J * k * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm, ← pow_add,
        mul_comm ((1 + δ / 2) ^ n)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity)
    _ ≤ p.cost := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by simp)))

/-- Section 3, for a fixed choice and ordering of the pivot and middle blocks. -/
theorem heavy_le (E : p.Layout) : Sparse.prob (p.heavy E) ≤ p.cost := by
  let : Finite (AddSubgroup p.Host) := DyadicSubgroups.finite_subgroups p.J k
  let : Fintype (AddSubgroup p.Host) := Fintype.ofFinite _
  have card : (Fintype.card (AddSubgroup p.Host) : ℝ) ≤ 2 ^ (p.J * k * k) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast DyadicSubgroups.count_all p.J k
  have hδ := p.hδ
  rw [prob_eq_pr]
  exact (Smooth.pr_mono (p.heavy_crossing E)).trans
    ((Smooth.pr_union (p.crossing E) (p.crossing_prob E)).trans
      ((mul_le_mul_of_nonneg_right card (by positivity)).trans p.crossing_cost))


end Regime
