module

public import Review.ExpansionProof.CoarseLocalization
public import Review.ExpansionProof.Compress
public import Review.ExpansionProof.LawHead
public import Review.ExpansionProof.TwoSideExposure

@[expose] public section

/-!
# Large atoms on long projected relations

At each depth the atom threshold is unchanged. Exposing up to H rows
increases the dimension gap and the target dimension by at most H each.
The cost of each head event is charged before summing over all labels.
-/

noncomputable section
namespace FiniteMath.Boundary.TwoSide

open Finset Filter
open scoped Classical

variable {m n H J k s : ℕ} {T β ξ w ρ δ d c z : ℝ}

/-- Remove the residual exceptional event and sum the charged events.
Each fixed set of labels uses a uniform bound over the enlarged targets. -/
private theorem sum_charges (hm : 1 ≤ m) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hc : 0 ≤ c)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hV : Module.finrank ℝ V ≤ k)
    (E : Finset (Fin m) → Sample m n → Prop)
    (hE : ∀ I, I.card ≤ H → prob ρ (pos ρ δ) (neg ρ δ) (E I) ≤ (3/4 : ℝ)^m ∧
      ∀ x y, (∀ j i, i ∈ I → x j i = y j i) → E I x → E I y)
    (hres : prob ρ (pos ρ δ) (neg ρ δ)
      (fun x => twoProjected ρ δ d (s + H) V x ∧ ¬∃ I, I.card ≤ H ∧ E I x) ≤ 2 * ξ^m)
    (hnext : ∀ I : Finset (Fin m), I.card ≤ H →
      ∀ V' : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V' ≤ k + H →
      prob ρ (pos ρ δ) (neg ρ δ) (twoProjected (m := m - I.card) ρ δ d s V') ≤ c) :
    prob ρ (pos ρ δ) (neg ρ δ) (twoProjected (m := m) ρ δ d (s + H) V) ≤
      2 * ξ^m + (((H : ℝ)+1) * (m : ℝ)^H) * ((3/4 : ℝ)^m * c) := by
  let S := (univ : Finset (Finset (Fin m))).filter fun I => I.card ≤ H
  let P := twoProjected (m := m) ρ δ d (s + H) V
  let R (x : Sample m n) := P x ∧ ¬∃ I, I.card ≤ H ∧ E I x
  let Q (I : Finset (Fin m)) (x : Sample m n) := E I x ∧ P x
  have hcover (x : Sample m n) (hx : P x) : R x ∨ ∃ I ∈ S, Q I x := by
    by_cases h : ∃ I, I.card ≤ H ∧ E I x
    · obtain ⟨I, hi, he⟩ := h
      exact Or.inr ⟨I, mem_filter.mpr ⟨mem_univ _, hi⟩, he, hx⟩
    exact Or.inl ⟨hx, h⟩
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hn hcover).trans ((prob_or_le hρ hp hn R _).trans ?_)
  refine add_le_add hres ((prob_exists_mem_le hρ hp hn S Q).trans ?_)
  refine (sum_le_card_nsmul S _ ((3/4 : ℝ)^m * c) ?_).trans ?_
  · intro I hi
    have hI := (mem_filter.mp hi).2
    exact (two_charge_le hρ hρ' hδ I hI (E I) (hE I hI).2 V hV (hnext I hI)).trans
      (mul_le_mul_of_nonneg_right (hE I hI).1 hc)
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Coarse.few_sets_card m H hm

/-- Each additional batch of H coordinates reduces the probability base
by a factor of 7/8, as long as the fixed residual base is smaller. -/
theorem projected_depth (hw : w ≤ 1) (hhead : HeadBound T β ξ w H) (hξ : 0 < ξ)
    (j : ℕ) (hj : ξ < (7/8 : ℝ)^j) (J k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n → n ≤ m+J →
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1/2 → (n : ℝ) * δ^2 ≤ T →
    ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V ≤ k →
      prob ρ (pos ρ δ) (neg ρ δ) (twoProjected (m := m) ρ δ (β^n) (j*H) V) ≤
        ((7/8 : ℝ)^j)^n := by
  induction j generalizing J k with
  | zero =>
    refine Eventually.of_forall fun n m _ _ ρ δ hρ hρ' hδ _ V _ => ?_
    rw [pow_zero, one_pow]
    exact prob_le_one hρ (pos_nonneg (hρ'.trans hw) hδ) (neg_nonneg (hρ'.trans hw) hδ)
      (pos_neg_sum ρ δ) _
  | succ j ih =>
    have hξ' := hj.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hj' := hj.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j))
    filter_upwards [eventually_ge_atTop (J+1), hhead J k, ih hj' (J+H) (k+H),
      eventually_step hξ hξ' j J H hj] with n hn he hi hr m hmn hnm ρ δ hρ hρ' hδ hb V hV
    obtain ⟨E, hE, hres⟩ := he m hmn hnm ρ δ hρ hρ' hδ hb V hV
    rw [Nat.succ_mul]
    refine le_trans ?_ (hr m hmn hnm)
    refine sum_charges (by omega) hρ (hρ'.trans hw) hδ (by positivity) V hV E hE (hres _) ?_
    intro I hI
    exact hi (m - I.card) (by omega) (by omega) ρ δ hρ hρ' hδ hb

/-- Except for probability at most zⁿ, every long left relation on the
square has fresh atom at zero at most βⁿ. The cutoff precedes n and the law. -/
theorem eventually_bad_le (hT : 0 ≤ T) (hβ : 1/2 < β) (hβ' : β < 1) (hz : 0 < z) :
    ∃ s : ℕ, ∃ w : ℝ, 2 ≤ s ∧ 0 < w ∧ w ≤ 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1/2 → (n : ℝ) * δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := n) ρ δ (β^n) s) ≤ z^n := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hz (by norm_num : (7/8 : ℝ) < 1)
  obtain ⟨ξ, hξ, hξ'⟩ := exists_between (by positivity : 0 < (7/8 : ℝ)^j)
  obtain ⟨w, H, hw, hw', hhead⟩ := exists_head_bound localization_target hT hβ hβ' hξ
  refine ⟨max 2 (j*H), w, le_max_left _ _, hw, hw', ?_⟩
  filter_upwards [projected_depth hw' hhead hξ j hξ' 0 0] with n hn ρ δ hρ hρ' hδ hb
  refine le_trans ?_ ((hn n le_rfl (by omega) ρ δ hρ hρ' hδ hb ⊥ (by simp)).trans
    (pow_le_pow_left₀ (by positivity) hj.le n))
  apply prob_mono hρ (pos_nonneg (hρ'.trans hw') hδ) (neg_nonneg (hρ'.trans hw') hδ)
  rintro x ⟨u, hu, hs, ha⟩
  exact bad_projected ⟨u, hu, (le_max_right _ _).trans_lt hs, ha⟩

end FiniteMath.Boundary.TwoSide
end
