module

public import FiniteMath.ExactWalk.Partition

@[expose] public section

/-!
# Conditional law of the two visible blocks

Each visible pattern records the signs at the coordinates selected by the
two bases. Summing over its fiber preserves all statistics of the visible
coordinates. After these signs are fixed, the remaining equations have
the residual matrix with a shifted target.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {N I : Type} [Fintype I] {k r n : ℕ}
variable (A : Matrix N I ℚ) (b : N → ℚ) (e : Split I k r n)

/-- Each atom is a quotient of two nonnegative counts. -/
theorem law_nonneg (w : Visible k r → Bit) : 0 ≤ law A b e w := by
  unfold law
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num)
    (sum_nonneg fun _ _ => by split <;> norm_num)

/-- Every positive atom has a full sign pattern realizing it. -/
theorem law_supported : supported A b e (law A b e) := by
  intro w hw
  by_contra hn
  have h (x : I → Bit) : ¬ (hits A b x ∧ x ∘ index e = w) := fun hx => hn ⟨x, hx⟩
  simp [law, h] at hw

/-- Averaging a statistic of the visible pattern is equivalent to averaging
its pullback over all full words attaining the target. -/
theorem law_expectation (g : (Visible k r → Bit) → ℝ) :
    (∑ w, law A b e w * g w) =
      (∑ x : I → Bit, if hits A b x then g (x ∘ index e) else 0) / Merge.hits A b := by
  unfold law
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  refine congrArg (fun z => z / Merge.hits A b) ?_
  apply sum_congr rfl
  intro x _
  by_cases hx : hits A b x <;> simp [hx]

/-- A target of positive sign mass induces a probability distribution. -/
theorem law_sum (hm : 0 < signMass A b) : (∑ w, law A b e w) = 1 := by
  simpa only [mul_one] using (law_expectation A b e (fun _ => 1)).trans
    (div_self (Merge.hits_pos hm).ne')

/-- The same unit mass in formulas written for an arbitrary finite index type
with classical equality, then specialized to the two visible blocks. -/
theorem law_sum_classical (hm : 0 < signMass A b) :
    letI : DecidableEq (Visible k r) := Classical.decEq _
    (∑ w, law A b e w) = 1 := by
  refine Eq.trans ?_ (law_sum A b e hm)
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- Visible pair correlations equal the corresponding full conditional moments. -/
theorem law_corr (i j : Visible k r) :
    corr (law A b e) i j = condPair A b (index e i) (index e j) := by
  refine Eq.trans ?_ (law_expectation A b e (fun w => vec w i * vec w j))
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- Subtract the contribution of the prescribed visible signs. -/
def remainingTarget (w : Visible k r → Bit) : N → ℚ :=
  b - (A.submatrix id (index e)).mulVec (fun j => (sign (w j) : ℚ))

private def splitBits : (I → Bit) ≃ ((Visible k r → Bit) × (Fin n → Bit)) where
  toFun x := (x ∘ index e, x ∘ rest e)
  invFun y := assemble e (y.1 ∘ Sum.inl, y.1 ∘ Sum.inr, y.2)
  left_inv x := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases j with j | j | j <;> simp [index, rest]
  right_inv y := by
    apply Prod.ext
    · funext i
      cases i <;> simp [index]
    · funext i
      simp [rest]

/-- With a visible pattern fixed, hitting the original target means exactly
that the residual signs hit the shifted target. -/
theorem hits_residual_iff (x : I → Bit) :
    hits A b x ↔ hits (residual A e) (remainingTarget A b e (x ∘ index e)) (x ∘ rest e) := by
  have h :
      A.mulVec (fun i => (sign (x i) : ℚ)) =
        (A.submatrix id (index e)).mulVec (fun j => (sign (x (index e j)) : ℚ)) +
        (residual A e).mulVec (fun j => (sign (x (rest e j)) : ℚ)) := by
    funext i
    rw [Matrix.mulVec, dotProduct, ← e.sum_comp (fun j => A i j * (sign (x j) : ℚ))]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, residual, index, rest, add_assoc]
  rw [hits, hits, h, remainingTarget, eq_sub_iff_add_eq', Function.comp_def, Function.comp_def]

private lemma fiber_sum (w : Visible k r → Bit) :
    (∑ x : I → Bit, if hits A b x ∧ x ∘ index e = w then (1 : ℝ) else 0) =
      Merge.hits (residual A e) (remainingTarget A b e w) := by
  let f (z : (Visible k r → Bit) × (Fin n → Bit)) : ℝ :=
    if hits (residual A e) (remainingTarget A b e z.1) z.2 ∧ z.1 = w then 1 else 0
  calc
    _ = ∑ x : I → Bit, f (splitBits e x) := by
      apply sum_congr rfl
      intro x _
      simp only [hits_residual_iff A b e x, f, splitBits, Equiv.coe_fn_mk]
    _ = ∑ z, f z := (splitBits e).sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single w]
      · simp only [f, and_true, hits, Merge.hits]
        exact sum_congr (by ext; simp) fun _ _ => rfl
      · intro u hu
        simp [f, hu]

/-- Exact conditional atom formula, including empty visible or residual blocks. -/
theorem law_eq_residual (w : Visible k r → Bit) :
    law A b e w = signMass (residual A e) (remainingTarget A b e w) /
      (2 ^ (k+r) * signMass A b) := by
  have hc : Fintype.card I = k + r + n := by
    rw [← Fintype.card_congr e]
    simp [add_assoc]
  rw [law, fiber_sum, Merge.signMass_hits, Merge.signMass_hits, hc, Fintype.card_fin, pow_add]
  change _ / Merge.hits A b = _
  by_cases hz : Merge.hits A b = 0
  · simp [hz]
  field_simp
  ring

variable [Fintype N] {p : ℝ}

/-- Apply the two-basis bound on each residual fiber to control every atom
of the projected conditional distribution. -/
theorem law_le (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (hm : 0 < signMass A b)
    (w : Visible k r → Bit) :
    law A b e w ≤
      (lazyMass p (residual A e) / (2 * (1 - 2*p)^2)^(residual A e).rank) /
        (2 ^ (k+r) * signMass A b) := by
  rw [law_eq_residual]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := (upper_admits hp hle 0).2 (residual A e) (remainingTarget A b e w) (Nat.zero_le _)
  rw [upper, div_pow, one_pow, one_div, inv_mul_eq_div] at h
  exact h

end LazyWalk.Exact
