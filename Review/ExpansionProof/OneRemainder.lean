module

public import Review.ExpansionProof.OneUniform

@[expose] public section

/-! # Resolving the signed row error down to the column scale -/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Filter Expansion
open scoped Classical

variable {a b s : ℕ} {D : Bool} {θ T : ℝ}

/-- For a fixed pair of offsets, measure the error in the signed direction
probability minus row sum. For the point event subtract the next tail. -/
def residual (exactRank : Bool) (D : Bool) (θ : ℝ) (a b t : ℕ) (ρ δ : ℝ) : ℝ :=
  rowGap D θ (t+a) (t+b) a ρ δ -
    if exactRank then rowGap D θ (t+a) (t+b) (a+1) ρ δ else 0

/-- Failures having no certificate on at most a·s of the rows. -/
def outside (s a b t : ℕ) (ρ δ : ℝ) : ℝ :=
  prob ρ (pos ρ δ) (neg ρ δ)
    (fun x : Sample (t+a) (t+b) => (realMat x).rank ≤ t ∧ ¬rowLocal a s x)

/-- Identify both signed quantities even at t = 0. -/
theorem residual_eq (D : Bool) (θ : ℝ) (a b t : ℕ) (ρ δ : ℝ) :
    let m := t+a
    let n := t+b
    let Z₀ := Z D θ m a n ρ (pos ρ δ) (neg ρ δ)
    let Z₁ := Z D θ m (a+1) n ρ (pos ρ δ) (neg ρ δ)
    residual false D θ a b t ρ δ =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank ≤ t) - Z₀ ∧
    residual true D θ a b t ρ δ =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => (realMat x).rank = t) - (Z₀-Z₁) := by
  simp only [residual, Bool.false_eq_true, ite_false, ite_true, sub_zero]
  rw [rowGap_add, rowGap, sub_sub_sub_comm]
  refine ⟨rfl, congrArg (· - _) ?_⟩
  simp only [prob, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> first | omega | simp

/-- Read a bound in the width n at n = t+b. The common dimension t
now controls the bias, so the wider estimate takes twice the budget. -/
private theorem at_offset (b : ℕ) {c ε : ℝ} {f : ℕ → ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcb : c < (1/2:ℝ)^b) (hε : 0 < ε)
    (h : ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε →
      ((t+b:ℕ):ℝ)*δ^2 ≤ 2*T → (D = true ∨ ρ = 0) → f t ρ δ ≤ c^(t+b)) :
    StrictRate D ((1/2)^b) T f := by
  refine ⟨c, ε, hc, hcb, hε, ?_⟩
  filter_upwards [h, eventually_ge_atTop b] with t ht hb ρ δ hρ hρε hδ hD
  have hle : ((t+b:ℕ):ℝ) ≤ 2*t := by exact_mod_cast (show t+b ≤ 2*t by omega)
  have hd := mul_le_mul_of_nonneg_right hle (sq_nonneg δ)
  rw [mul_assoc] at hd
  have hc₁ := hcb.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  exact (ht ρ δ hρ hρε (hd.trans (mul_le_mul_of_nonneg_left hδ (by norm_num))) hD).trans
    (pow_le_pow_of_le_one hc.le hc₁ (Nat.le_add_right _ _))

/-- The next tail has a strict error at the current column scale.
Going to a smaller positive cutoff changes it by strictly less than
that scale, even if the smaller cutoff is itself below its own range. -/
theorem next_small (a b : ℕ) (T : ℝ) (D : Bool) (hθ : 0 < θ) (hq : θ ≤ (1/2:ℝ)^b) :
    StrictRate D ((1/2)^b) T (fun t ρ δ => |rowGap D θ (t+a) (t+b) (a+1) ρ δ|) := by
  have hlt : (1/2:ℝ)^(b+1) < (1/2:ℝ)^b := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have hg : StrictRate D ((1/2)^b) T
      (fun t ρ δ => |rowGap D ((1/2)^b) (t+a) (t+b) (a+1) ρ δ|) := by
    obtain ⟨c, ε, hc, hcq, hε, _, h⟩ := wide_tail (a+1) (b+1) (by omega) (by omega) (2*T) D hlt
    refine at_offset b hc hcq hε ?_
    filter_upwards [(tendsto_add_atTop_nat b).eventually h] with t ht ρ δ hρ hρε hδ hD
    exact ht ρ δ hρ hρε hδ hD (t+a) (by omega)
  refine (hg.add (cutoff_rate_of_le a b (a+1) T D hθ hq)).mono ?_
  intro t _ ρ δ _ _ _ _
  rw [abs_sub_comm (Z D θ _ _ _ _ _ _)]
  exact abs_sub_le _ _ _

/-- The same positive event represents both signed discrepancies
to strictly better exponential precision than the column scale. -/
theorem residual_rate (a b : ℕ) (ha : 0 < a) (T : ℝ) (D : Bool)
    (hθ : 0 < θ) (hq : θ ≤ (1/2:ℝ)^b) :
    ∃ S : ℕ, ∀ s : ℕ, S ≤ s → ∀ e : Bool,
      StrictRate D ((1/2)^b) T (fun t ρ δ =>
        |residual e D θ a b t ρ δ - outside s a b t ρ δ|) := by
  obtain ⟨S, hS⟩ := wide_local a ha (2*T) D hθ
  refine ⟨S, fun s hs e => ?_⟩
  have he : StrictRate D ((1/2)^b) T (fun t ρ δ =>
      |rowGap D θ (t+a) (t+b) a ρ δ - outside s a b t ρ δ|) := by
    obtain ⟨c, ε, hc, hcθ, hε, h⟩ := hS s hs
    refine at_offset b hc (hcθ.trans_le hq) hε ?_
    filter_upwards [(tendsto_add_atTop_nat b).eventually h] with t ht ρ δ hρ hρε hδ hD
    rw [rowGap_add, sub_right_comm]
    unfold outside
    have hsplit (E F : Sample (t+a) (t+b) → Prop) :
        prob ρ (pos ρ δ) (neg ρ δ) E - prob ρ (pos ρ δ) (neg ρ δ) (fun x => E x ∧ ¬F x) =
        prob ρ (pos ρ δ) (neg ρ δ) (fun x => E x ∧ F x) := by
      simp only [prob, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF]
    rw [hsplit]
    exact ht t (by omega) ρ δ hρ hρε hδ hD
  cases e
  · simpa only [residual, Bool.false_eq_true, ite_false, sub_zero] using he
  · refine (he.add (next_small a b T D hθ hq)).mono ?_
    intro t _ ρ δ _ _ _ _
    simp only [residual, ite_true]
    rw [sub_right_comm]
    exact abs_sub _ _

end FiniteMath.Boundary.OneSide
end
