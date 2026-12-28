module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Review.SymmCountCollisionProof.Law

@[expose] public section

/-! # Slow growth of collision entropy gives a heavy coset -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

theorem FreimanRuzsa.transport {C : ℕ} (h : FreimanRuzsa p C) (A : Finset W) (M : ℝ)
    (hA : A.Nonempty) (hM : ((A + A).card : ℝ) ≤ M * A.card) :
    ∃ (H : Submodule (ZMod p) W) (T : Finset W),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H := by
  let e : W ≃ₗ[ZMod p] (Fin (Module.finrank (ZMod p) W) → ZMod p) :=
    (Module.finBasis (ZMod p) W).equivFun
  have c : ∀ B : Finset W, (B.image e).card = B.card := fun B =>
    card_image_of_injective _ e.injective
  have hs : A.image e + A.image e = (A + A).image e := by
    ext x
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add e a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_add e a b).symm⟩
  obtain ⟨H, T, h1, h2, h3⟩ := h _ (A.image e) M (hA.image e) (by rw [hs, c, c]; exact hM)
  refine ⟨H.comap e.toLinearMap, T.image e.symm, ?_, ?_, ?_⟩
  · rwa [card_image_of_injective _ e.symm.injective]
  · rw [← c A]
    refine le_trans (le_of_eq ?_) h2
    exact Nat.card_congr ⟨fun x => ⟨e x.1, x.2⟩, fun x => ⟨e.symm x.1, by
      change e (e.symm x.1) ∈ H; rw [e.apply_symm_apply]; exact x.2⟩,
      fun x => Subtype.ext (e.symm_apply_apply x.1), fun x => Subtype.ext (e.apply_symm_apply x.1)⟩
  · intro a ha
    obtain ⟨t, ht, h⟩ := h3 (e a) (mem_image_of_mem e ha)
    refine ⟨e.symm t, mem_image_of_mem _ ht, ?_⟩
    change e (a - e.symm t) ∈ H
    rw [map_sub, e.apply_symm_apply]; exact h

theorem pow_two_mul (a b : ℝ) : (2:ℝ)^a * (2:ℝ)^b = (2:ℝ)^(a+b) := (Real.rpow_add two_pos a b).symm

theorem pow_two_le {a b : ℝ} (h : a ≤ b) : (2:ℝ)^a ≤ (2:ℝ)^b :=
  Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem pow_two_nat (a : ℝ) (n : ℕ) : ((2:ℝ)^a)^n = (2:ℝ)^(a*n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]

theorem two_pos_pow (a : ℝ) : 0 < (2:ℝ)^a := Real.rpow_pos_of_pos two_pos a

/-- The atoms of middle size carry most of the collision probability of the sum. -/
theorem middle_atoms {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ) (hμ : IsLaw μ)
    (h D η : ℝ) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (h1 : collide μ ≤ (2:ℝ)^(D-h)) (h2 : (2:ℝ)^(-(h+η)) ≤ collide (conv μ μ)) :
    let L := D + η + 8
    let A := (univ : Finset G).filter fun x => (2:ℝ)^(-h-3*L) ≤ μ x ∧ μ x ≤ (2:ℝ)^(-h+3*L)
    (2:ℝ)^(3*h-13*L) ≤ energy A ∧ (A.card : ℝ) ≤ (2:ℝ)^(h+3*L) := by
  intro L A
  have hL : L = D + η + 8 := rfl
  let ν : G → ℝ := fun x => if x ∈ A then μ x else 0
  let a : G → ℝ := fun x => if (2:ℝ)^(-h+3*L) < μ x then μ x else 0
  let b : G → ℝ := fun x => if μ x < (2:ℝ)^(-h-3*L) then μ x else 0
  have mA : ∀ x, x ∈ A ↔ (2:ℝ)^(-h-3*L) ≤ μ x ∧ μ x ≤ (2:ℝ)^(-h+3*L) := fun x => by simp [A]
  have hlt : (2:ℝ)^(-h-3*L) ≤ (2:ℝ)^(-h+3*L) := pow_two_le (by linarith)
  have split : ∀ x, μ x = ν x + a x + b x := by
    intro x
    simp only [ν, a, b, mA]
    by_cases q1 : (2:ℝ)^(-h+3*L) < μ x
    · have : ¬ μ x < (2:ℝ)^(-h-3*L) := not_lt.2 (hlt.trans q1.le)
      simp [q1, this]
    · by_cases q2 : μ x < (2:ℝ)^(-h-3*L)
      · simp [q1, q2]
      · simp [q1, q2, not_lt.1 q1, not_lt.1 q2]
  have ν0 : ∀ x, 0 ≤ ν x := fun x => by simp only [ν]; split_ifs; exacts [hμ.nonneg x, le_rfl]
  have a0 : ∀ x, 0 ≤ a x := fun x => by simp only [a]; split_ifs; exacts [hμ.nonneg x, le_rfl]
  have b0 : ∀ x, 0 ≤ b x := fun x => by simp only [b]; split_ifs; exacts [hμ.nonneg x, le_rfl]
  have νt : ∑ x, ν x ≤ 1 := by
    rw [← hμ.total]; exact sum_le_sum fun x _ => by
      have := split x; have := a0 x; have := b0 x; linarith
  have at' : ∑ x, a x ≤ (2:ℝ)^(D-3*L) := by
    calc ∑ x, a x ≤ ∑ x, (2:ℝ)^(h-3*L) * μ x^2 := sum_le_sum fun x _ => by
          simp only [a]; split_ifs with q
          · have h3 : 1 ≤ (2:ℝ)^(h-3*L) * μ x := by
              calc (1:ℝ) = (2:ℝ)^(h-3*L) * (2:ℝ)^(-h+3*L) := by
                    rw [pow_two_mul, show h-3*L+(-h+3*L) = 0 by ring, Real.rpow_zero]
                _ ≤ _ := by gcongr
            have := mul_le_mul_of_nonneg_right h3 (hμ.nonneg x)
            linarith
          · positivity
      _ = (2:ℝ)^(h-3*L) * collide μ := by rw [← mul_sum]; rfl
      _ ≤ (2:ℝ)^(h-3*L) * (2:ℝ)^(D-h) := by gcongr
      _ = _ := by rw [pow_two_mul]; congr 1; ring
  have bt : collide b ≤ (2:ℝ)^(-h-3*L) := by
    calc collide b ≤ ∑ x, (2:ℝ)^(-h-3*L) * μ x := sum_le_sum fun x _ => by
          simp only [b]; split_ifs with q
          · rw [sq]; exact mul_le_mul_of_nonneg_right q.le (hμ.nonneg x)
          · have := hμ.nonneg x; rw [zero_pow two_ne_zero]; positivity
      _ = _ := by rw [← mul_sum, hμ.total, mul_one]
  have e1 : ∀ z, conv μ μ z = conv ν ν z + (conv a μ z + conv b μ z + conv a ν z + conv b ν z) := by
    intro z
    rw [conv_comm a ν, conv_comm b ν]
    unfold conv
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [split x, split (z - x)]; ring
  have hν : collide ν ≤ (2:ℝ)^(D-h) := by
    refine le_trans (sum_le_sum fun x _ => ?_) h1
    have := split x; have := a0 x; have := b0 x; have := ν0 x
    gcongr; linarith
  have small : ∀ g : G → ℝ, (∀ x, 0 ≤ g x) → ∑ x, g x ≤ 1 → collide g ≤ (2:ℝ)^(D-h) →
      collide (conv a g) ≤ (2:ℝ)^(-h-3*L) ∧ collide (conv b g) ≤ (2:ℝ)^(-h-3*L) := by
    intro g g0 gt gc
    constructor
    · calc collide (conv a g) ≤ (∑ x, a x)^2 * collide g := collide_conv_le a g a0
        _ ≤ ((2:ℝ)^(D-3*L))^2 * (2:ℝ)^(D-h) := by
            have : 0 ≤ ∑ x, a x := sum_nonneg fun x _ => a0 x
            have := collide_nonneg g
            gcongr
        _ = (2:ℝ)^((D-3*L)*2 + (D-h)) := by rw [pow_two_nat, pow_two_mul]; norm_num
        _ ≤ _ := pow_two_le (by linarith)
    · rw [conv_comm]
      calc collide (conv g b) ≤ (∑ x, g x)^2 * collide b := collide_conv_le g b g0
        _ ≤ 1^2 * (2:ℝ)^(-h-3*L) := by
            have : 0 ≤ ∑ x, g x := sum_nonneg fun x _ => g0 x
            have := collide_nonneg b
            gcongr
        _ = _ := by ring
  obtain ⟨s1, s2⟩ := small μ hμ.nonneg hμ.total.le h1
  obtain ⟨s3, s4⟩ := small ν ν0 νt hν
  have low : (2:ℝ)^(-h-η-2) ≤ collide (conv ν ν) := by
    have h3 : collide (conv μ μ) ≤ 2 * collide (conv ν ν) + 8 * (collide (conv a μ) +
        collide (conv b μ) + collide (conv a ν) + collide (conv b ν)) := by
      unfold collide
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [e1 z]
      nlinarith [sq_nonneg (conv ν ν z - (conv a μ z + conv b μ z + conv a ν z + conv b ν z)),
        sq_nonneg (conv a μ z - conv b μ z), sq_nonneg (conv a ν z - conv b ν z),
        sq_nonneg (conv a μ z + conv b μ z - (conv a ν z + conv b ν z))]
    have h4 : 32 * (2:ℝ)^(-h-3*L) ≤ 2 * (2:ℝ)^(-h-η-2) := by
      have : (32:ℝ) = (2:ℝ)^(5:ℝ) := by norm_num
      have h2' : (2:ℝ) = (2:ℝ)^(1:ℝ) := by norm_num
      calc 32 * (2:ℝ)^(-h-3*L) = (2:ℝ)^(5 + (-h-3*L)) := by rw [this, pow_two_mul]
        _ ≤ (2:ℝ)^(1 + (-h-η-2)) := pow_two_le (by linarith)
        _ = _ := by rw [← pow_two_mul, Real.rpow_one]
    have h5 : (2:ℝ)^(-(h+η)) = 4 * (2:ℝ)^(-h-η-2) := by
      have : (4:ℝ) = (2:ℝ)^(2:ℝ) := by norm_num
      rw [this, pow_two_mul]; congr 1; ring
    linarith
  have up := collide_conv_energy A ν ((2:ℝ)^(-h+3*L)) ν0
    (fun x hx => by simp only [ν, hx, ite_true]; exact ((mA x).1 hx).2)
    (fun x hx => by simp only [ν, hx, ite_false])
  constructor
  · have h3 : (2:ℝ)^(4*h-12*L) * (2:ℝ)^(-h-η-2) ≤ energy A := by
      calc _ ≤ (2:ℝ)^(4*h-12*L) * (((2:ℝ)^(-h+3*L))^4 * energy A) := by
            gcongr; exact low.trans up
        _ = energy A := by
            rw [← mul_assoc, pow_two_nat, pow_two_mul,
              show 4*h-12*L + (-h+3*L)*((4:ℕ):ℝ) = 0 by push_cast; ring, Real.rpow_zero, one_mul]
    refine le_trans ?_ h3
    rw [pow_two_mul]; exact pow_two_le (by linarith)
  · have h3 : (A.card : ℝ) * (2:ℝ)^(-h-3*L) ≤ 1 := by
      rw [← hμ.total, ← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun x hx => ((mA x).1 hx).1).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => hμ.nonneg x)
    calc (A.card : ℝ) = (A.card : ℝ) * (2:ℝ)^(-h-3*L) * (2:ℝ)^(h+3*L) := by
          rw [mul_assoc, pow_two_mul, show -h-3*L+(h+3*L) = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ 1 * (2:ℝ)^(h+3*L) := by gcongr
      _ = _ := one_mul _

/-- The constant in the exponent of the mass of the heavy coset. -/
def slowConstant (C : ℕ) : ℝ := 467 * C + 32

/-- The lemma "slow growth gives a heavy coset". -/
theorem slow {C : ℕ} (hFR : FreimanRuzsa p C) (μ : W → ℝ) (hμ : IsLaw μ)
    (h D η : ℝ) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (h1 : collide μ ≤ (2:ℝ)^(D-h)) (h2 : (2:ℝ)^(-(h+η)) ≤ collide (conv μ μ)) :
    ∃ (H : Submodule (ZMod p) W) (x : W), (Nat.card H : ℝ) ≤ (2:ℝ)^(h+3*(D+η+8)) ∧
      (2:ℝ)^(-(slowConstant C * (D+η+8))) ≤ ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y := by
  obtain ⟨en, cA⟩ := middle_atoms μ hμ h D η hD hη h1 h2
  set L := D + η + 8 with hL
  set A := (univ : Finset W).filter fun x => (2:ℝ)^(-h-3*L) ≤ μ x ∧ μ x ≤ (2:ℝ)^(-h+3*L) with hA
  have L8 : 8 ≤ L := by linarith
  have enp : (0:ℝ) < energy A := lt_of_lt_of_le (two_pos_pow _) en
  have neA : A.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h0; rw [h0] at enp; simp [energy] at enp
  have hcube : (energy A : ℝ) ≤ (A.card:ℝ)^3 := by exact_mod_cast energy_le A
  have lowA : (2:ℝ)^(h-5*L) ≤ A.card := by
    by_contra hcon
    have : (A.card:ℝ)^3 < ((2:ℝ)^(h-5*L))^3 := by
      have := not_le.1 hcon; gcongr
    rw [pow_two_nat] at this
    have := pow_two_le (a := (h-5*L)*((3:ℕ):ℝ)) (b := 3*h-13*L) (by push_cast; linarith)
    linarith
  obtain ⟨B, hB, b1, b2⟩ := bsg A neA ((2:ℝ)^(23*L)) (by
      calc (1:ℝ) = (2:ℝ)^(0:ℝ) := (Real.rpow_zero 2).symm
        _ ≤ _ := pow_two_le (by linarith)) (by
      rw [div_le_iff₀ (two_pos_pow _)]
      calc (A.card:ℝ)^3 ≤ ((2:ℝ)^(h+3*L))^3 := by gcongr
        _ = (2:ℝ)^((h+3*L)*((3:ℕ):ℝ)) := pow_two_nat _ _
        _ ≤ (2:ℝ)^(3*h-13*L+23*L) := pow_two_le (by push_cast; linarith)
        _ = (2:ℝ)^(3*h-13*L) * (2:ℝ)^(23*L) := (pow_two_mul _ _).symm
        _ ≤ _ := by gcongr)
  have cB0 : (0:ℝ) < B.card := lt_of_lt_of_le (by have := neA.card_pos; positivity) b1
  have neB : B.Nonempty := card_pos.1 (by exact_mod_cast cB0)
  have hdiff : ((B - B).card : ℝ) ≤ (2:ℝ)^(25+230*L) * B.card := by
    refine b2.trans (le_of_eq ?_)
    rw [pow_two_nat, ← Real.rpow_natCast 2 25, pow_two_mul]
    congr 2; push_cast; ring
  have hsum : ((B + B).card : ℝ) ≤ (2:ℝ)^(50+460*L) * B.card := by
    have q := pluennecke_ruzsa_inequality_nsmul_sub neB B 2
    rw [two_nsmul] at q
    have q' : ((B + B).card : ℝ) ≤ (((B - B).card : ℝ) / B.card)^2 * B.card := by
      have hb : (B.card : ℚ≥0) ≠ 0 := by exact_mod_cast neB.card_pos.ne'
      have q1 : ((B + B).card : ℚ≥0) * B.card ≤ ((B - B).card : ℚ≥0)^2 := by
        calc ((B + B).card : ℚ≥0) * B.card
            ≤ (((B - B).card : ℚ≥0) / B.card)^2 * B.card * B.card := by gcongr
          _ = _ := by field_simp
      have q2 : ((B + B).card : ℝ) * B.card ≤ ((B - B).card : ℝ)^2 := by exact_mod_cast q1
      have : (((B - B).card : ℝ) / B.card)^2 * B.card = ((B - B).card : ℝ)^2 / B.card := by
        field_simp
      rw [this, le_div_iff₀ cB0]; exact q2
    calc _ ≤ _ := q'
      _ ≤ ((2:ℝ)^(25+230*L))^2 * B.card := by
          gcongr
          rw [div_le_iff₀ cB0]; exact hdiff
      _ = _ := by rw [pow_two_nat]; congr 2; push_cast; ring
  obtain ⟨H, T, t1, t2, t3⟩ := hFR.transport B _ neB hsum
  have cH : (Nat.card H : ℝ) ≤ (2:ℝ)^(h+3*L) := by
    calc (Nat.card H : ℝ) ≤ B.card := by exact_mod_cast t2
      _ ≤ A.card := by exact_mod_cast card_le_card hB
      _ ≤ _ := cA
  have cT : (T.card : ℝ) ≤ (2:ℝ)^((51+460*L)*C) := by
    refine t1.trans (le_of_eq ?_)
    have e2 : 2 * (2:ℝ)^(50+460*L) = (2:ℝ)^(51+460*L) := by
      calc 2 * (2:ℝ)^(50+460*L) = (2:ℝ)^(1:ℝ) * (2:ℝ)^(50+460*L) := by rw [Real.rpow_one]
        _ = _ := by rw [pow_two_mul]; congr 1; ring
    rw [e2, pow_two_nat]
  have neT : T.Nonempty := by
    obtain ⟨b, hb⟩ := neB
    obtain ⟨t, ht, -⟩ := t3 b hb; exact ⟨t, ht⟩
  have cT0 : (0:ℝ) < T.card := by exact_mod_cast neT.card_pos
  obtain ⟨x, hx, hxB⟩ : ∃ x ∈ T, (B.card:ℝ) / T.card ≤ ((B.filter fun b => b - x ∈ H).card : ℝ) := by
    refine exists_le_of_sum_le neT ?_
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ cT0.ne']
    have : B ⊆ T.biUnion fun x => B.filter fun b => b - x ∈ H := fun b hb => by
      obtain ⟨t, ht, h⟩ := t3 b hb
      exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hb, h⟩⟩
    exact_mod_cast (card_le_card this).trans card_biUnion_le
  refine ⟨H, x, cH, ?_⟩
  have m1 : ((B.filter fun b => b - x ∈ H).card : ℝ) * (2:ℝ)^(-h-3*L) ≤
      ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y := by
    rw [← nsmul_eq_mul, ← sum_const]
    have hs : B.filter (fun b => b - x ∈ H) ⊆ univ.filter fun y => y - x ∈ H := fun y hy =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
    refine le_trans (sum_le_sum fun y hy => ?_) (sum_le_sum_of_subset_of_nonneg hs
      fun y _ _ => hμ.nonneg y)
    exact (mem_filter.1 (hB (mem_filter.1 hy).1)).2.1
  refine le_trans ?_ m1
  have b1' : (2:ℝ)^(h-28*L-3) ≤ B.card := by
    refine le_trans ?_ b1
    rw [le_div_iff₀ (by positivity)]
    calc (2:ℝ)^(h-28*L-3) * (8 * (2:ℝ)^(23*L)) = (2:ℝ)^(h-5*L) := by
          rw [show (8:ℝ) = (2:ℝ)^(3:ℝ) by norm_num, pow_two_mul, pow_two_mul]; congr 1; ring
      _ ≤ _ := lowA
  calc (2:ℝ)^(-(slowConstant C * L))
      ≤ (2:ℝ)^(h-28*L-3) * (2:ℝ)^(-((51+460*L)*C)) * (2:ℝ)^(-h-3*L) := by
        rw [pow_two_mul, pow_two_mul]
        refine pow_two_le ?_
        unfold slowConstant
        have : (0:ℝ) ≤ C := Nat.cast_nonneg C
        nlinarith
    _ ≤ (B.card:ℝ) / T.card * (2:ℝ)^(-h-3*L) := by
        gcongr
        rw [Real.rpow_neg two_pos.le, div_eq_mul_inv]
        gcongr
    _ ≤ _ := by gcongr

end FiniteMath.SymmCount
