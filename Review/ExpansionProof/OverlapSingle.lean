module

public import Review.ExpansionProof.OverlapCount
public import Review.ExpansionProof.SupportBinomial

@[expose] public section

/-! # Relative counts and the length restriction for one pivot -/

noncomputable section
namespace FiniteMath.Boundary.Core.Overlap

open Finset

variable {k u v h : ℕ} {f g : Form k}

/-- Clearing the denominator removes all dependence on how the union
of the supports is placed among the free inputs. -/
theorem scaled_pair (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j))
    (ha : Aligned f g) (hu : (support f).card = u) (hv : (support g).card = v)
    (hh : (support f ∩ support g).card = h) :
    (valid f ∩ valid g).card * 2^(u+v-h) = joint u v h * 2^k := by
  have hs : (support f ∪ support g).card = u+v-h := Nat.eq_sub_of_add_eq
    (by rw [← hu, ← hv, ← hh, card_union_add_card_inter])
  have hb : (support f ∪ support g).card ≤ k := by simpa using card_le_univ (support f ∪ support g)
  rw [card_pair hf hg ha, hu, hv, hh, ← hs, mul_assoc, ← pow_add, Nat.sub_add_cancel hb]

theorem pair_eq (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j))
    (ha : Aligned f g) (hu : (support f).card = u) (hv : (support g).card = v)
    (hh : (support f ∩ support g).card = h) {a b : ℕ}
    (hr : b * joint u v h = a * 2^(u+v-h)) :
    b * (valid f ∩ valid g).card = a * 2^k := by
  apply Nat.mul_right_cancel (by positivity : 0 < (2:ℕ)^(u+v-h))
  rw [mul_assoc, scaled_pair hf hg ha hu hv hh, ← mul_assoc, hr, mul_right_comm]

theorem half_bound (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j))
    (ha : Aligned f g) (hu : (support f).card = u) (hv : (support g).card = v)
    (hh : (support f ∩ support g).card = h)
    (hs : 2^k ≤ 2 * (valid f ∩ valid g).card) :
    2^(u+v-h) ≤ 2 * joint u v h := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^k)
  rw [mul_comm _ (2^k), mul_assoc, ← scaled_pair hf hg ha hu hv hh, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hs

/-- With a form paired against itself only its two middle binomial
layers remain. Adding them amounts to adjoining the output sign. -/
theorem joint_self {n : ℕ} (hn : Odd n) :
    joint n n n = (n+1).choose ((n+1)/2) := by
  obtain ⟨r, hr⟩ := hn
  have h (t : ℕ) : ways n 0 t = if good n t then 1 else 0 := by simp [ways]
  rw [joint, Nat.sub_self, sum_eq_add r (r+1) (by omega)]
  · have h₀ : good n r := Or.inr hr.symm
    have h₁ : good n (r+1) := Or.inl (by omega)
    rw [h, h, ite_eq_left h₀, ite_eq_left h₁, show (n+1)/2 = r+1 by omega]
    simp only [mul_one]
    exact (Nat.choose_succ_succ n r).symm
  · rintro t _ ⟨ha, hb⟩
    have hn' : ¬good n t := by unfold good; omega
    rw [h, ite_eq_right hn', mul_zero, mul_zero]
  · simp only [mem_range]
    omega
  · simp only [mem_range]
    omega

theorem single_eq (hf : ∀ j, ternary (coeff f j)) (hu : (support f).card = u)
    {a b : ℕ} (hr : b * joint u u u = a * 2^u) :
    b * (valid f).card = a * 2^k := by
  simpa only [inter_self] using pair_eq hf hf (aligned_self f) hu hu
    (by rw [inter_self, hu] : (support f ∩ support f).card = u)
    (a := a) (b := b) (by rwa [Nat.add_sub_cancel])

theorem triple (hf : ∀ j, ternary (coeff f j)) (hu : (support f).card = 3) :
    4 * (valid f).card = 3 * 2^k :=
  single_eq hf hu (by decide +kernel)

theorem five (hf : ∀ j, ternary (coeff f j)) (hu : (support f).card = 5) :
    8 * (valid f).card = 5 * 2^k :=
  single_eq hf hu (by decide +kernel)

theorem seven (hf : ∀ j, ternary (coeff f j)) (hu : (support f).card = 7) :
    64 * (valid f).card = 35 * 2^k :=
  single_eq hf hu (by decide +kernel)

theorem long (hf : ∀ j, ternary (coeff f j)) (hu : 9 ≤ (support f).card) :
    2 * (valid f).card < 2^k := by
  by_contra! hs
  have hn : (valid f).Nonempty := card_pos.mp (by
    have h : 0 < (2:ℕ)^k := by positivity
    omega)
  have hm := half_bound hf hf (aligned_self f) rfl rfl
    (congrArg card (inter_self (support f))) (by rwa [inter_self])
  rw [Nat.add_sub_cancel, joint_self (odd hf hn)] at hm
  have hmu : (1/2:ℝ)^2 ≤ Expansion.mu ((support f).card+1) := by
    rw [Expansion.le_mu_iff, pow_succ]
    omega
  have hb := Expansion.lt_four_pow_of_le_mu hmu
  have h : ∀ s : Fin (4^2),
      2^s.val ≤ s.val.choose (s.val/2) * 2^2 → s.val ≤ 8 := by decide +kernel
  have : (support f).card+1 ≤ 8 := h ⟨_, hb⟩ (Expansion.le_mu_iff.mp hmu)
  omega

end FiniteMath.Boundary.Core.Overlap
end
