module

public import Review.ExpansionProof.ExpansionTail

@[expose] public section

/-! # The finite expansion for both cumulative and point probabilities -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Filter Finset
open scoped Classical

variable {t a b : ℕ} {D : Bool} {ρ δ θ : ℝ}

/-- The rank probabilities at dimensions t+a and t+b. The point formula
subtracts the next tail, whose list still uses the original cutoff. -/
def formulasAt (D : Bool) (B : ℝ) (a b t : ℕ) (ρ δ θ : ℝ) : Prop :=
  let m := t + a
  let n := t + b
  let Z₀ := sides D B m n a b ρ δ
  let Z₁ := sides D B m n (a + 1) (b + 1) ρ δ
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank ≤ t) - Z₀| ≤ θ ^ n ∧
  |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank = t) -
    (Z₀ - Z₁)| ≤ θ ^ n

theorem prob_rank_eq_succ (r p q : ℝ) (m l t : ℕ) :
    prob r p q (fun x : Sample m l => (realMat x).rank = t+1) =
      prob r p q (fun x : Sample m l => (realMat x).rank ≤ t+1) -
        prob r p q (fun x : Sample m l => (realMat x).rank ≤ t) := by
  rw [eq_sub_iff_add_eq]
  simp only [prob, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> first | omega | simp

private theorem point_error (p q x y : ℝ) :
    |(p-q) - (x-y)| ≤ |p-x| + |q-y| := by
  rw [show (p-q) - (x-y) = (p-x) - (q-y) by ring]
  exact abs_sub _ _

/-- Both tail errors use the original cutoff. The second tail uses the same
matrix dimensions and increases both defects by one. -/
theorem formulasAt_of_tail_errors {B : ℝ}
    (he : tailError D B a b (t+1) ρ δ +
      tailError D B (a+1) (b+1) t ρ δ ≤ θ^(t+1+b)) :
    formulasAt D B a b (t+1) ρ δ θ := by
  unfold tailError at he
  rw [show t+(a+1) = t+1+a by omega, show t+(b+1) = t+1+b by omega] at he
  unfold formulasAt
  dsimp only
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans he, ?_⟩
  rw [prob_rank_eq_succ]
  exact (point_error _ _ _ _).trans he

/-- Absorb both the sum of the two errors and the fixed shift from t to
the number of columns into a single strict increase in rate. -/
theorem merge_shifted {c d B : ℝ} (hc : 0 < c) (hd : 0 < d) (hcB : c < B)
    (hdB : d < B) (b : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < B ∧ ∀ᶠ t : ℕ in atTop, c^(t+1) + d^t ≤ θ^(t+1+b) := by
  let C := max c d
  obtain ⟨θ, hCθ, hθB⟩ := exists_between (max_lt hcB hdB)
  have hC : 0 < C := hc.trans_le (le_max_left _ _)
  have hθ := hC.trans hCθ
  refine ⟨θ, hθ, hθB, ?_⟩
  filter_upwards [Square.eventually_poly_mul_pow hC.le hCθ ((c+1)/θ^(1+b)) 0] with t ht
  rw [pow_zero, mul_one, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hθ _),
    ← pow_add, ← Nat.add_assoc] at ht
  calc
    _ = c * c^t + d^t := by rw [pow_succ']
    _ ≤ c * C^t + C^t := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (le_max_left _ _) _) hc.le)
      (pow_le_pow_left₀ hd.le (le_max_right _ _) _)
    _ = (c+1) * C^t := by ring
    _ ≤ _ := ht.le

/-- Both rank formulas hold at any dyadic cutoff at least as large as
the endpoint cutoff. This includes the half-leading cutoff used later. -/
theorem finite_expansion_at (h : UnlocalizedTail) (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hk : k ≤ a+b-1) (T : ℝ) (D : Bool) :
    ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < (1/2:ℝ)^k ∧ 0 < ρ₀ ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) → formulasAt D ((1/2:ℝ)^k) a b t ρ δ θ := by
  obtain ⟨c, ε, hc, hcB, hε, h₀⟩ := tail_rate h k a b ha hb hk T D
  obtain ⟨d, η, hd, hdB, hη, h₁⟩ := tail_rate h k (a+1) (b+1)
    (by omega) (by omega) (by omega) T D
  obtain ⟨θ, hθ, hθB, hmerge⟩ := merge_shifted hc hd hcB hdB b
  refine ⟨θ, min ε η, hθ, hθB, lt_min hε hη, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h₀.and h₁).and hmerge)
  filter_upwards [eventually_gt_atTop N] with t ht ρ δ hρ hρ' hδ hD
  obtain _ | t := t
  · omega
  obtain ⟨hρε, hρη⟩ := le_min_iff.mp hρ'
  have hδ' : (t:ℝ)*δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ t)) (sq_nonneg δ)).trans hδ
  have hx := (hN (t+1) ht.le).1.1 ρ δ hρ hρε hδ hD
  have hy := (hN t (by omega)).1.2 ρ δ hρ hρη hδ' hD
  exact formulasAt_of_tail_errors ((add_le_add hx hy).trans (hN t (by omega)).2)

end FiniteMath.Boundary.Expansion
end
