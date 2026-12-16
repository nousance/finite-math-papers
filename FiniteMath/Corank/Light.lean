module

public import FiniteMath.Corank.Events

@[expose] public section

/-!
# Counting the light graphs at a fixed coordinate order

For deficiency b there are three costs bounded by 2^(nb) each, from
the projected witnesses, the change in subgroup size and the subgroup
choices. The simultaneous grid estimate pays 2^(-10nb). We keep the
saving 2^(-7nb) through the bound for one deficiency class.
-/

noncomputable section
namespace Regime
open GraphLaw DyadicSubgroups
open scoped DyadicDual

variable {n k : ℕ} {δ τ : ℝ} (p : Regime n k δ τ) (E : p.Layout)

def hasWitnesses (b : ℕ) (P : AddSubgroup p.Host) (v : Graph P p.a p.m) : Prop :=
  ∃ z : Fin b → P, Witness.Prescribes (ZMod (2 ^ p.L)) z ∧
    GridCount.compatible Grid.u z p.r v.2.1

def lightAt (b : ℕ) (P : AddSubgroup p.Host) (W : SignRank.Square n) : Prop :=
  ∃ v : Graph P p.a p.m, p.hasWitnesses b P v ∧
    Nat.card P * π (output E P v) ≤ 1 + δ/2 ∧ annihilates (output E P v) W

/-- Numerical comparison for one subgroup of order g. -/
private lemma charge {J b : ℕ} {g B : ℝ} (hg : 0 < g) (hB : 0 ≤ B)
    (hl : 2 ^ (J * k) ≤ 2 ^ (b * J) * g) (hu : g ≤ 2 ^ (J * k)) (hj : J * k ≤ n) :
    g ^ b / 2 ^ (10 * n * b) * B ^ n / g ^ k ≤
      B ^ n / (2 ^ (k * b * J) * 2 ^ (J * k * k + 7 * n * b)) := by
  have hlow := pow_le_pow_left₀ (by positivity) hl k
  have hupp := pow_le_pow_left₀ hg.le hu b
  rw [mul_pow, ← pow_mul, ← pow_mul] at hlow
  rw [← pow_mul] at hupp
  rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (g ^ b), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
  calc
    _ = g ^ b * 2 ^ (k * b * J + 7 * n * b) * 2 ^ (J * k * k) := by
      rw [pow_add, pow_add]
      ring
    _ ≤ (2 : ℝ) ^ (J * k * b) * 2 ^ (k * b * J + 7 * n * b) *
        (2 ^ (b * J * k) * g ^ k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hupp (by positivity)) hlow
        (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (3 * (J * k * b) + 7 * (n * b)) * g ^ k := by
      rw [← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hg.le _)
      apply pow_le_pow_right₀ (by norm_num)
      have hb := Nat.mul_le_mul_right b hj
      rw [mul_assoc 10]
      omega

private lemma lightAt_le {b : ℕ} {P : AddSubgroup p.Host} (hb : HasDeficiency b P) :
    Smooth.pr (p.lightAt E b P) ≤
      (1 + δ/2) ^ n / (2 ^ (k * b * p.J) * 2 ^ (p.J * k * k + 7 * n * b)) := by
  have hB : 0 ≤ 1 + δ/2 := by have := p.hδ; positivity
  have hw : Smooth.pr (p.hasWitnesses b P) ≤
      (Nat.card P : ℝ) ^ b / 2 ^ (10 * n * b) := by
    have hu := GridCount.dyadic_union (P := P) (a := p.a) (Fin b) p.hJ p.hpow p.hgrid
    rw [Fintype.card_fin] at hu
    exact hu
  rw [← prob_eq_pr]
  refine (fixed_union E P _ hw hB).trans (charge (Nat.cast_pos.mpr Nat.card_pos) hB ?_ ?_ ?_)
  · exact_mod_cast hb.card_bound
  · have hg : Nat.card P ≤ 2 ^ (p.J * k) := by
      rw [← card_ambient]
      exact Nat.card_le_card_of_injective (fun x : P => x.val) Subtype.val_injective
    exact_mod_cast hg
  · exact (Nat.le_add_left _ _).trans p.hcut

/-- A single deficiency class including b = 0 for the full subgroup. -/
theorem light_class_le (b : ℕ) :
    Smooth.pr (fun W => ∃ P : AddSubgroup p.Host, HasDeficiency b P ∧ p.lightAt E b P W) ≤
      (p.J + 1 : ℝ) ^ k * (1 + δ/2) ^ n / 2 ^ (p.J * k * k + 7 * n * b) := by
  let _ : Finite (AddSubgroup p.Host) := finite_subgroups p.J k
  let D := {P : AddSubgroup p.Host // HasDeficiency b P}
  let _ : Fintype D := Fintype.ofFinite D
  let event (W : SignRank.Square n) (P : D) := p.lightAt E b P.val W
  have hcard : (Fintype.card D : ℝ) ≤ (p.J + 1 : ℝ) ^ k * 2 ^ (k * b * p.J) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast count_deficient p.J k b
  have hB : 0 ≤ 1 + δ/2 := by have := p.hδ; positivity
  refine le_trans ?_ ((Smooth.pr_union event (fun P => p.lightAt_le E P.property)).trans ?_)
  · apply Smooth.pr_mono
    rintro W ⟨P, hb, hW⟩
    exact ⟨⟨P, hb⟩, hW⟩
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  field_simp

/-- At most k + 1 classes. Their additional savings can be discarded. -/
theorem light_le : Sparse.prob (p.light E) ≤ p.cost := by
  let event (W : SignRank.Square n) (b : Fin (k+1)) :=
    ∃ P : AddSubgroup p.Host, HasDeficiency b.val P ∧ p.lightAt E b.val P W
  have h (b : Fin (k+1)) : Smooth.pr (fun W => event W b) ≤
      (p.J + 1 : ℝ) ^ k * (1 + δ/2) ^ n / 2 ^ (p.J * k * k) := by
    have := p.hδ
    apply (p.light_class_le E b.val).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  rw [prob_eq_pr]
  refine le_trans ?_ ((Smooth.pr_union event h).trans_eq ?_)
  · apply Smooth.pr_mono
    rintro W ⟨b, hb, P, hp, hW⟩
    exact ⟨⟨b, Nat.lt_succ_of_le hb⟩, P, hp, hW⟩
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, cost]
  ring

end Regime
