module

public import FiniteMath.Corank.Smooth

@[expose] public section

/-! # An estimate for many masks with unequal weights

The uniform measure on the masks in the companion estimate is replaced by any
measure of mass at most one whose atoms are small. -/

noncomputable section
namespace MarginGood
open Finset Smooth
open scoped BigOperators Classical

variable {G I : Type*} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]

/-- The mass of a set of masks. -/
def mass (ν : Cube I → ℝ) (p : Cube I → Prop) : ℝ := ∑ x, if p x then ν x else 0

lemma span_mass {ν : Cube I → ℝ} {ν₀ : ℝ} (h0 : 0 ≤ ν₀) (h : ∀ x, ν x ≤ ν₀) {s : ℕ}
    (t : Fin s → Cube I) :
    mass ν (fun x => x ∈ Submodule.span (ZMod 2) (Set.range t)) ≤ 2 ^ s * ν₀ := by
  calc _ ≤ ∑ x : Cube I, flag (x ∈ Submodule.span (ZMod 2) (Set.range t)) * ν₀ := by
        apply sum_le_sum
        intro x _
        by_cases hx : x ∈ Submodule.span (ZMod 2) (Set.range t) <;> simp [flag, hx, h x]
    _ ≤ _ := by
        rw [← sum_mul]
        gcongr
        exact span_size t

/-- Ordered independent tuples in a set of large mass, counted with their masses. -/
theorem independent_mass {ν : Cube I → ℝ} {ν₀ : ℝ} (n0 : ∀ x, 0 ≤ ν x) (h0 : 0 ≤ ν₀)
    (h : ∀ x, ν x ≤ ν₀) (p : Cube I → Prop) (s : ℕ) (big : 2 ^ (s + 1) * ν₀ ≤ mass ν p) :
    (mass ν p / 2) ^ s ≤
      ∑ t : Fin s → Cube I, if LinearIndependent (ZMod 2) t ∧ ∀ j, p (t j) then ∏ j, ν (t j) else 0 := by
  have m0 : 0 ≤ mass ν p := sum_nonneg fun x _ => by split_ifs <;> [exact n0 x; exact le_rfl]
  induction s with
  | zero => simp
  | succ s ih =>
    have big' : 2 ^ (s + 1) * ν₀ ≤ mass ν p := by
      refine le_trans ?_ big
      gcongr
      · norm_num
      · omega
    rw [pow_succ, ← (Fin.consEquiv fun _ : Fin (s + 1) => Cube I).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (ih big') (by positivity)) ?_
    rw [sum_mul]
    apply sum_le_sum
    intro t _
    by_cases ht : LinearIndependent (ZMod 2) t ∧ ∀ j, p (t j)
    · rw [ite_eq_left ht]
      have room : mass ν p / 2 ≤
          ∑ x, if p x ∧ x ∉ Submodule.span (ZMod 2) (Set.range t) then ν x else 0 := by
        have a1 := span_mass h0 h t
        have a2 : mass ν p ≤ (∑ x, if p x ∧ x ∉ Submodule.span (ZMod 2) (Set.range t) then ν x else 0) +
            mass ν (fun x => x ∈ Submodule.span (ZMod 2) (Set.range t)) := by
          unfold mass
          rw [← sum_add_distrib]
          apply sum_le_sum
          intro x _
          have := n0 x
          by_cases h1 : p x <;> by_cases h2 : x ∈ Submodule.span (ZMod 2) (Set.range t) <;>
            simp [h1, h2, this]
        have a3 : 2 ^ (s + 1) * ν₀ = 2 * (2 ^ s * ν₀) := by ring
        rw [a3] at big'
        linarith
      have P0 : 0 ≤ ∏ j, ν (t j) := prod_nonneg fun _ _ => n0 _
      refine (mul_le_mul_of_nonneg_left room P0).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hx : p x ∧ x ∉ Submodule.span (ZMod 2) (Set.range t)
      · have good : LinearIndependent (ZMod 2) (Fin.cons x t : Fin (s + 1) → Cube I) ∧
            ∀ j, p ((Fin.cons x t : Fin (s + 1) → Cube I) j) := by
          refine ⟨ht.1.finCons hx.2, ?_⟩
          rw [Fin.forall_fin_succ]
          exact ⟨hx.1, fun i => ht.2 i⟩
        rw [ite_eq_left hx]
        have e : (Fin.consEquiv fun _ : Fin (s + 1) => Cube I) (x, t) = Fin.cons x t := rfl
        rw [e, ite_eq_left good, Fin.prod_univ_succ]
        simp [mul_comm]
      · rw [ite_eq_right hx, mul_zero]
        split_ifs
        · exact prod_nonneg fun _ _ => n0 _
        · exact le_rfl
    · rw [ite_eq_right ht, zero_mul]
      apply sum_nonneg
      intro x _
      split_ifs
      · exact prod_nonneg fun _ _ => n0 _
      · exact le_rfl

/-- The estimate for many masks. The group is killed by a power of two. -/
theorem masks {n : ℕ} (hG : ∀ g : G, (2 ^ n : ℕ) • g = 0) {ν : Cube I → ℝ} {ν₀ τ : ℝ}
    (n0 : ∀ x, 0 ≤ ν x) (total : ∑ x, ν x ≤ 1) (h0 : 0 ≤ ν₀) (h : ∀ x, ν x ≤ ν₀) (s : ℕ)
    (hτ : 0 < τ) (hs : 2 ^ (s + 1) * ν₀ ≤ τ) (A : G → Prop) :
    pr (fun v : I → G => τ ≤ mass ν fun x => A (binarySum v x)) ≤ (2 * pr A / τ) ^ s := by
  have TB := binary_tuple_bound (I := I) hG s
  have key : (τ / 2) ^ s * pr (fun v : I → G => τ ≤ mass ν fun x => A (binarySum v x)) ≤ pr A ^ s := by
    calc _ = 𝔼 v : I → G, (τ / 2) ^ s * flag (τ ≤ mass ν fun x => A (binarySum v x)) := by
          rw [pr, mul_expect]
      _ ≤ 𝔼 v : I → G, ∑ t : Fin s → Cube I, (∏ j, ν (t j)) *
            flag (LinearIndependent (ZMod 2) t ∧ ∀ j, A (binarySum v (t j))) := by
          apply expect_le_expect
          intro v _
          by_cases hv : τ ≤ mass ν fun x => A (binarySum v x)
          · rw [flag, ite_eq_left hv, mul_one]
            refine le_trans (pow_le_pow_left₀ (by positivity) (by linarith) s)
              ((independent_mass n0 h0 h _ s (hs.trans hv)).trans (le_of_eq ?_))
            apply sum_congr rfl
            intro t _
            by_cases ht : LinearIndependent (ZMod 2) t ∧ ∀ j, A (binarySum v (t j)) <;> simp [flag, ht]
          · rw [flag, ite_eq_right hv, mul_zero]
            exact sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun _ _ => n0 _) (flag_nonneg _)
      _ = ∑ t : Fin s → Cube I, (∏ j, ν (t j)) *
            pr (fun v : I → G => LinearIndependent (ZMod 2) t ∧ ∀ j, A (binarySum v (t j))) := by
          rw [expect_sum_comm]
          apply sum_congr rfl
          intro t _
          rw [pr, mul_expect]
      _ ≤ ∑ t : Fin s → Cube I, (∏ j, ν (t j)) * pr A ^ s := by
          apply sum_le_sum
          intro t _
          apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => n0 _)
          by_cases ht : LinearIndependent (ZMod 2) t
          · refine le_trans (pr_mono fun v hv => hv.2) (TB.uniform t ht A)
          · simp only [ht, false_and]
            simp only [pr, flag, ite_false, expect_const_zero]
            exact pow_nonneg (pr_nonneg _) _
      _ = (∑ x, ν x) ^ s * pr A ^ s := by
          rw [← sum_mul]
          congr 1
          have := (Finset.prod_univ_sum (fun _ : Fin s => (univ : Finset (Cube I))) (fun _ x => ν x))
          rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at this
          exact this.symm
      _ ≤ 1 * pr A ^ s := by
          gcongr
          · exact pow_nonneg (pr_nonneg _) _
          · exact pow_le_one₀ (sum_nonneg fun x _ => n0 x) total
      _ = _ := one_mul _
  have e : (2 * pr A / τ) ^ s = pr A ^ s / (τ / 2) ^ s := by
    rw [← div_pow]; congr 1; field_simp
  rw [e, le_div_iff₀ (by positivity), mul_comm]
  exact key

end MarginGood
