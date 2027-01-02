module

public import Review.BallsSpectrumProof.Final

@[expose] public section

/-! # The rectangles -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc Filter Topology
open scoped Classical

variable {r a b : ℕ}

/-- The first j columns more and more rows: the value tends to the one with both columns marked. -/
lemma rect_lim (hr : 1 ≤ r) : Tendsto (fun j : ℕ => P r (univ : Finset (Fin j × Fin 2))) atTop (𝓝 (top r 2)) := by
  have val (j : ℕ) : PP r (univ : Finset (Fin j × Fin 2)) ∅ univ = top r 2 := by
    rw [PP_price hr]
    have e : rest (univ : Finset (Fin j × Fin 2)) ∅ univ = ∅ := by ext ⟨i, j⟩; simp [mem_rest]
    have one {S T : Finset (Fin r → ℕ)} (h : Alph S T) : compatible S T (∅ : Finset (Fin j × Fin 2)) = 1 := by
      have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
      have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
      unfold compatible
      rw [filter_true_of_mem (by simp), card_product, Fintype.card_piFinset_const, Fintype.card_piFinset_const]
      push_cast; exact div_self (by positivity)
    rw [e, one (alph_A hr), one (alph_Q hr), card_A, card_Q]
    simp [top, add_comm]
  obtain ⟨θ, θ0, θ1, t1, t2, -⟩ := theta hr
  have s j := step hr θ1 t1 t2 (univ : Finset (Fin j × Fin 2)) (R := ∅) (R' := ∅) (C := ∅) (C' := univ)
    (disjoint_empty_right _) (disjoint_empty_left _) (D := j) (fun i hi => by simp at hi) (fun i _ => by
      have : dC (rest (univ : Finset (Fin j × Fin 2)) ∅ ∅) i = j := by
        unfold dC; simp_rw [mem_rest]; simp
      exact this.ge)
  simp only [empty_union, val, PP_empty hr] at s
  have pw : Tendsto (fun t : ℕ => top r 2 + 2 * θ ^ t) atTop (𝓝 (top r 2)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ0.le θ1).const_mul (2 : ℝ)).const_add (top r 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds pw (fun j => (s j).1) fun j => by simpa using (s j).2

lemma alt_sum (k : ℕ) : ∑ i : Fin (2 * k), (-1 : ℝ) ^ (i : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i)]
  induction k with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, pow_succ, pow_mul]; norm_num

theorem rectangles (hr : 1 ≤ r) :
    (∀ k, 1 ≤ k → Lim r (PP r (univ : Finset (Fin (2 * k) × Fin 2)) ∅ ∅)) ∧
    StrictAnti (fun k : ℕ => PP r (univ : Finset (Fin (2 * k) × Fin 2)) ∅ ∅) ∧
    Tendsto (fun k : ℕ => PP r (univ : Finset (Fin (2 * k) × Fin 2)) ∅ ∅) atTop
      (𝓝 (((1 / ((r : ℝ) + 1)) ^ 2 + (1 / 4) ^ r) / 2)) := by
  refine ⟨fun k _ => ?_, fun k k' h => ?_, ?_⟩
  · rw [PP_empty hr]
    refine realize hr (σ := fun i => (-1) ^ (i : ℕ)) (τ := fun i => (-1) ^ (i : ℕ)) (fun i => neg_one_pow_eq_or ℝ _)
      (fun i => neg_one_pow_eq_or ℝ _) ⟨fun i => ?_, fun j => ?_⟩
    · simp [Fin.sum_univ_two]
    · simpa using alt_sum k
  · dsimp only; rw [PP_empty hr, PP_empty hr, rect_value, rect_value]; exact z_anti hr (by omega)
  · simp_rw [PP_empty hr]
    have e : ((1 / ((r : ℝ) + 1)) ^ 2 + (1 / 4) ^ r) / 2 = top r 2 := by
      have : (1 / 4 : ℝ) ^ r = (1 / 2 ^ r) ^ 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]; simp
      unfold top; rw [this]
    rw [e]
    exact (rect_lim hr).comp (tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k) tendsto_id)

theorem largest_value (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) :
    IsGreatest (SS r j) (((1 / ((r : ℝ) + 1)) ^ (j + 1) + (1 / 2) ^ (r * (j + 1))) / 2) := by
  have : (1 / 2 : ℝ) ^ (r * (j + 1)) = (1 / 2 ^ r) ^ (j + 1) := by rw [pow_mul]; simp
  rw [this]; exact largest_left hr hj

end BallsSpec
