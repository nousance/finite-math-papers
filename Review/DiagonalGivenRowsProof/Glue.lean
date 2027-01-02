module

public import Review.DiagonalGivenRowsProof.Couple
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Coupling two uniform laws through independent bits -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalGiven
open Finset
open scoped Classical

theorem ham_tri {N : ℕ} (x y z : Fin N → Bool) : ham x y ≤ ham x z + ham y z := by
  rw [ham, ham, ham, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> simp

/-- The uniform mass function on S. -/
def uni {α : Type*} (S : Finset α) (x : α) : ℝ := if x ∈ S then 1 / (#S : ℝ) else 0

theorem uni_nonneg {α : Type*} (S : Finset α) (x : α) : 0 ≤ uni S x := by rw [uni]; split_ifs <;> positivity

theorem uni_sum {α : Type*} [Fintype α] (S : Finset α) (f : α → ℝ) : ∑ x, uni S x * f x = (∑ x ∈ S, f x) / #S := by
  simp only [uni, ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]; ring

theorem uni_one {α : Type*} [Fintype α] {S : Finset α} (hS : S.Nonempty) : ∑ x, uni S x = 1 := by
  have := uni_sum S fun _ => (1 : ℝ)
  simp only [mul_one, sum_const, nsmul_eq_mul] at this
  rw [this, div_self]
  exact_mod_cast hS.card_pos.ne'

theorem uni_ent {N : ℕ} {δ c : ℝ} {S : Finset (Fin N → Bool)} (hS : S.Nonempty) (hc : ∀ x ∈ S, pw δ x = c) (c0 : 0 < c) :
    ent δ (uni S) = -Real.log (#S * c) := by
  have s0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  rw [ent, uni_sum, Real.log_mul s0.ne' c0.ne']
  have : ∑ x ∈ S, (Real.log (uni S x) - Real.log (pw δ x)) = ∑ x ∈ S, (-Real.log #S - Real.log c) := by
    refine sum_congr rfl fun x hx => ?_
    rw [hc x hx, uni, if_pos hx, one_div, Real.log_inv]
  rw [this, sum_const, nsmul_eq_mul]; field_simp; ring

theorem glue {N : ℕ} {δ c t : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (c0 : 0 < c) {S1 S2 : Finset (Fin N → Bool)} (n1 : S1.Nonempty)
    (n2 : S2.Nonempty) (e1 : ∀ x ∈ S1, pw δ x = c) (e2 : ∀ x ∈ S2, pw δ x = c) :
    ∃ w : (Fin N → Bool) → (Fin N → Bool) → ℝ, (∀ x y, 0 ≤ w x y) ∧ (∀ x, ∑ y, w x y = uni S1 x) ∧ (∀ y, ∑ x, w x y = uni S2 y) ∧
      ∑ x, ∑ y, w x y * ham x y ≤ t * (-Real.log (#S1 * c) - Real.log (#S2 * c)) + 2 * N / t := by
  obtain ⟨w1, a1, b1, c1, d1⟩ := couple h0 h1 ht N (uni S1) (uni_nonneg S1)
  obtain ⟨w2, a2, b2, c2, d2⟩ := couple h0 h1 ht N (uni S2) (uni_nonneg S2)
  rw [uni_one n1, uni_ent n1 e1 c0] at d1
  rw [uni_one n2, uni_ent n2 e2 c0] at d2
  simp only [uni_one n1, one_mul] at c1
  simp only [uni_one n2, one_mul] at c2
  have np : ∀ z : Fin N → Bool, 0 < pw δ z := fun z => pw_pos h0 h1 z
  have s1 : ∀ (x z) (g : ℝ), ∑ y, w1 x z * w2 y z / pw δ z * g = w1 x z * g := by
    intro x z g
    rw [← sum_mul, ← sum_div, ← mul_sum, c2]
    have := (np z).ne'; field_simp
  have s2 : ∀ (y z) (g : ℝ), ∑ x, w1 x z * w2 y z / pw δ z * g = w2 y z * g := by
    intro y z g
    rw [← sum_mul, ← sum_div, ← sum_mul, c1]
    have := (np z).ne'; field_simp
  refine ⟨fun x y => ∑ z, w1 x z * w2 y z / pw δ z, fun x y => sum_nonneg fun z _ => div_nonneg (mul_nonneg (a1 _ _) (a2 _ _)) (np z).le, ?_, ?_, ?_⟩
  · intro x; rw [sum_comm, ← b1 x]
    exact sum_congr rfl fun z _ => by have := s1 x z 1; simpa using this
  · intro y; rw [sum_comm, ← b2 y]
    exact sum_congr rfl fun z _ => by have := s2 y z 1; simpa using this
  · have k : ∑ x, ∑ y, (∑ z, w1 x z * w2 y z / pw δ z) * ham x y ≤
        ∑ x, ∑ y, ∑ z, (w1 x z * w2 y z / pw δ z * ham x z + w1 x z * w2 y z / pw δ z * ham y z) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ham_tri x y z) (div_nonneg (mul_nonneg (a1 _ _) (a2 _ _)) (np z).le)
    refine k.trans ?_
    simp only [sum_add_distrib]
    have e3 : ∑ x, ∑ y, ∑ z, w1 x z * w2 y z / pw δ z * ham x z = ∑ x, ∑ z, w1 x z * ham x z := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun z _ => s1 x z _
    have e4 : ∑ x, ∑ y, ∑ z, w1 x z * w2 y z / pw δ z * ham y z = ∑ y, ∑ z, w2 y z * ham y z := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun z _ => s2 y z _
    rw [e3, e4]
    refine (add_le_add d1 d2).trans (le_of_eq ?_)
    rw [Real.log_one]; ring

/-! ## Tables -/

variable {m n : ℕ}

/-- A table as a vector of bits. -/
def flat (m n : ℕ) : (Fin m → Fin n → Bool) ≃ (Fin (m * n) → Bool) :=
  (Equiv.curry (Fin m) (Fin n) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

theorem flat_apply (H : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) : flat m n H (finProdFinEquiv (i, j)) = H i j := by
  simp [flat, Equiv.arrowCongr]

/-- The number of places where two tables differ. -/
def mis (H H' : Fin m → Fin n → Bool) : ℝ := ∑ i, ∑ j, if H i j = H' i j then 0 else 1

theorem ham_flat (H H' : Fin m → Fin n → Bool) : ham (flat m n H) (flat m n H') = mis H H' := by
  rw [ham, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, mis]
  simp only [flat_apply]

theorem pw_flat (δ : ℝ) (H : Fin m → Fin n → Bool) : pw δ (flat m n H) = ∏ i, ∏ j, bw δ (H i j) := by
  rw [pw, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [flat_apply]

theorem glue_tab {δ c t : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (c0 : 0 < c) {S1 S2 : Finset (Fin m → Fin n → Bool)} (n1 : S1.Nonempty)
    (n2 : S2.Nonempty) (e1 : ∀ H ∈ S1, ∏ i, ∏ j, bw δ (H i j) = c) (e2 : ∀ H ∈ S2, ∏ i, ∏ j, bw δ (H i j) = c) :
    ∃ w : (Fin m → Fin n → Bool) → (Fin m → Fin n → Bool) → ℝ, (∀ x y, 0 ≤ w x y) ∧ (∀ x, ∑ y, w x y = uni S1 x) ∧ (∀ y, ∑ x, w x y = uni S2 y) ∧
      ∑ x, ∑ y, w x y * mis x y ≤ t * (-Real.log (#S1 * c) - Real.log (#S2 * c)) + 2 * ((m : ℝ) * n) / t := by
  have u : ∀ (S : Finset (Fin m → Fin n → Bool)) x, uni (S.map (flat m n).toEmbedding) (flat m n x) = uni S x := by
    intro S x; simp [uni]
  obtain ⟨w, a, b, d, e⟩ := glue (S1 := S1.map (flat m n).toEmbedding) (S2 := S2.map (flat m n).toEmbedding) h0 h1 ht c0
    (n1.map) (n2.map)
    (by intro x hx; obtain ⟨H, hH, rfl⟩ := mem_map.mp hx; exact (pw_flat δ H).trans (e1 H hH))
    (by intro x hx; obtain ⟨H, hH, rfl⟩ := mem_map.mp hx; exact (pw_flat δ H).trans (e2 H hH))
  refine ⟨fun x y => w (flat m n x) (flat m n y), fun _ _ => a _ _, ?_, ?_, ?_⟩
  · intro x; rw [(flat m n).sum_comp fun y => w (flat m n x) y, b, u]
  · intro y; rw [(flat m n).sum_comp fun x => w x (flat m n y), d, u]
  · rw [card_map, card_map, ← (flat m n).sum_comp] at e
    refine le_trans (le_of_eq ?_) (e.trans (le_of_eq (by push_cast; ring)))
    refine sum_congr rfl fun x _ => ?_
    rw [← (flat m n).sum_comp]
    exact sum_congr rfl fun y _ => by rw [ham_flat]

end DiagonalGiven
