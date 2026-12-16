module

public import FiniteMath.FiniteLaw.JSSHeavyChoose
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Equality in the unordered graph bound

Suppose all eligible graphs accept a common atypical event A and
their typical hits are pairwise disjoint. For R = m+1 the clipped
unordered estimate is attained. The inequality d u ≤ 1 for the number d
of eligible graphs follows from normalization and their common typical hit mass u.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {X V : Type*} [Fintype X] [Fintype V]
variable {p u d : ℝ}

private theorem flag_shared_union (B : V → Prop) (P : Prop) (E : V → Prop)
    (hb : ∃ v, B v)
    (hsub : ∀ v, B v → P → E v)
    (hpair : ∀ v w, B v → B w → v ≠ w → E v → E w → P) :
    flag (∃ v, B v ∧ E v) = flag P + ∑ v, flag (B v) * (flag (E v) - flag P) := by
  by_cases hp : P
  · obtain ⟨v, hv⟩ := hb
    have he : ∃ v, B v ∧ E v := ⟨v, hv, hsub v hv hp⟩
    have hz : ∀ w, flag (B w) * (flag (E w) - flag P) = 0 := by
      intro w
      by_cases hw : B w
      · simp [flag, hp, hsub w hw hp]
      · simp [flag, hw]
    simp only [hz, sum_const_zero, add_zero]
    simp [flag, hp, he]
  by_cases he : ∃ v, B v ∧ E v
  · obtain ⟨v, hv, hv'⟩ := he
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · simp [flag, hp, hv, hv', show ∃ v, B v ∧ E v from ⟨v, hv, hv'⟩]
    · intro w _ hne
      by_cases hw : B w
      · have h : ¬E w := fun he => hp (hpair w v hw hv hne he hv')
        simp [flag, hp, h]
      · simp [flag, hw]
  · have hz : ∀ v, flag (B v) * (flag (E v) - flag P) = 0 := by
      intro v
      by_cases hv : B v
      · have h : ¬E v := fun hx => he ⟨v, hv, hx⟩
        simp [flag, hp, h]
      · simp [flag, hv]
    simp only [hz, sum_const_zero, add_zero]
    simp [flag, hp, he]

/-- A common intersection is counted once, and every remaining hit is unique. -/
theorem hitMass_shared_union (μ : X → ℝ) (B : V → Prop)
    (P : X → Prop) (E : V → X → Prop) (hb : ∃ v, B v)
    (hsub : ∀ v, B v → ∀ x, P x → E v x)
    (hpair : ∀ v w, B v → B w → v ≠ w → ∀ x, E v x → E w x → P x) :
    hitMass μ (fun x => ∃ v, B v ∧ E v x) =
      hitMass μ P + ∑ v, flag (B v) * (hitMass μ (E v) - hitMass μ P) := by
  calc
    _ = ∑ x, μ x * (flag (P x) +
        ∑ v, flag (B v) * (flag (E v x) - flag (P x))) := by
      unfold hitMass
      refine sum_congr rfl fun x _ => congrArg (μ x * ·) ?_
      exact flag_shared_union B (P x) (fun v => E v x) hb
        (fun v hv => hsub v hv x) (fun v w hv hw hne => hpair v w hv hw hne x)
    _ = _ := by
      simp only [hitMass, mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring

private lemma clipped_sum (m : ℕ) (hd : 1 ≤ d) (hu : 0 ≤ u) (hdu : d * u ≤ 1) :
    ∑ ℓ ∈ range (m + 1), (m.choose ℓ : ℝ) * (p ^ ℓ * min 1 (d * u ^ (m - ℓ))) =
      p ^ m + d * ((p + u) ^ m - p ^ m) := by
  have hd0 : 0 ≤ d := le_trans zero_le_one hd
  have hu1 : u ≤ 1 := (le_mul_of_one_le_left hu hd).trans hdu
  have hs (ℓ : ℕ) (hℓ : ℓ ∈ range m) : min 1 (d * u ^ (m - ℓ)) = d * u ^ (m - ℓ) := by
    have h := mem_range.mp hℓ
    exact min_eq_right ((mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hu hu1 (by omega : m - ℓ ≠ 0)) hd0).trans hdu)
  rw [sum_range_succ, add_pow, sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, min_eq_left hd,
    add_sub_cancel_right]
  rw [mul_sum, add_comm]
  congr 1
  refine sum_congr rfl fun ℓ hℓ => ?_
  rw [hs ℓ hℓ]
  ring

/-- The upper bound in heavy_rows_choose at R = m+1 is attained for any family
with common atypical hits and disjoint typical hits of equal mass. -/
theorem heavy_rows_choose_equality (m : ℕ) (wRow : X → ℝ)
    (hpos : ∀ y, 0 ≤ wRow y) (hsum : ∑ y, wRow y = 1)
    (A : X → Prop) (B : V → Prop) (G : V → X → Prop)
    (hb : ∃ v, B v) (hsub : ∀ v, B v → ∀ y, A y → G v y)
    (hpair : ∀ v w, B v → B w → v ≠ w → ∀ y, G v y → G w y → A y)
    (hA : hitMass wRow A = p)
    (hG : ∀ v, B v → hitMass wRow (fun y => ¬A y ∧ G v y) = u) :
    hitMass (rowProduct wRow) (fun x : Fin m → X => ∃ v, B v ∧ ∀ i, G v (x i)) =
      (m.choose (m+1) : ℝ) * p ^ (m+1) +
      ∑ ℓ ∈ range (m+1), (m.choose ℓ : ℝ) *
        (p ^ ℓ * min 1 (Fintype.card V * pr B * u ^ (m - ℓ))) := by
  have hd : (1 : ℝ) ≤ Fintype.card V * pr B := by
    obtain ⟨v, hv⟩ := hb
    rw [pr, Fintype.card_mul_expect]
    simpa only [flag, ite_eq_left hv] using
      (single_le_sum (s := univ) (f := fun v => flag (B v))
        (fun _ _ => Smooth.flag_nonneg _) (mem_univ v))
  have hfull (v : V) (hv : B v) : hitMass wRow (G v) = p + u := by
    rw [← hA, ← hG v hv, hitMass, hitMass, hitMass, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases ha : A y
    · simp [flag, ha, hsub v hv y ha]
    · simp [flag, ha]
  have hp : 0 ≤ p := (hitMass_nonneg hpos A).trans_eq hA
  have hu : 0 ≤ u := by
    obtain ⟨v, hv⟩ := hb
    exact (hitMass_nonneg hpos _).trans_eq (hG v hv)
  have hdu : Fintype.card V * pr B * u ≤ 1 := by
    have hbound : hitMass wRow (fun y => ∃ v, B v ∧ G v y) ≤ 1 := by
      refine (hitMass_mono hpos (p' := fun _ => True) (fun _ _ => trivial)).trans_eq ?_
      simp [hitMass, flag, hsum]
    rw [hitMass_shared_union wRow B A G hb hsub hpair, hA] at hbound
    refine le_trans (le_add_of_nonneg_left hp) (le_trans ?_ hbound)
    rw [pr, Fintype.card_mul_expect, sum_mul]
    refine le_of_eq (congrArg (p + ·) (sum_congr rfl fun v _ => ?_))
    by_cases hv : B v
    · rw [hfull v hv, add_sub_cancel_left]
    · simp [flag, hv]
  let P := fun x : Fin m → X => ∀ i, A (x i)
  let E := fun v (x : Fin m → X) => ∀ i, G v (x i)
  have hP : hitMass (rowProduct wRow) P = p^m := by
    rw [show P = (fun x => ∀ i, A (x i)) from rfl, hitMass_rowProduct wRow (fun _ => A)]
    simp [hA]
  have hE (v : V) (hv : B v) : hitMass (rowProduct wRow) (E v) = (p+u)^m := by
    rw [show E v = (fun x => ∀ i, G v (x i)) from rfl,
      hitMass_rowProduct wRow (fun _ => G v)]
    simp [hfull v hv]
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul, zero_add,
    clipped_sum m hd hu hdu]
  rw [hitMass_shared_union (rowProduct wRow) B P E hb
    (fun v hv x hx i => hsub v hv _ (hx i))
    (fun v w hv hw hne x hx hy i => hpair v w hv hw hne _ (hx i) (hy i)), hP,
    pr, Fintype.card_mul_expect, sum_mul]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : B v
  · rw [hE v hv]
  · simp [flag, hv]

end JSS
