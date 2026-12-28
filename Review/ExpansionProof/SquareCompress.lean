module

public import Review.ExpansionProof.SquareRates
public import Review.ExpansionProof.Coarse
public import Review.ExpansionProof.Head
public import Review.NearFair.RefinedCompressible.SmallSubsets

@[expose] public section

/-! # Applying localization to a pair-free singular square -/

noncomputable section
namespace FiniteMath.Boundary.Square
open Finset Filter
open NearFair.RefinedCompressible (smallSubsets mem_smallSubsets smallSubsets_card_le)
open scoped Classical

def leftCompressed {n : ℕ} (α ν : ℝ) (x : Sample n n) : Prop :=
  ¬ full (mat x) ∧ pairFree x ∧ Compressible α ν ⊥ x

/-- A localized head is either dependent in a pair-free array, or independent.
In the latter case only its necessary event is retained before exposing all
other rows. Its probability and the conditional dependence bound multiply. -/
theorem compression_gap (T : ℝ) (hT : 0 ≤ T) :
    ∃ α ν w C : ℝ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ν ∧ ν ≤ 1 ∧ 0 < w ∧ 0 < C ∧ C < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ) (leftCompressed (n := n) α ν) ≤ C^n := by
  obtain ⟨α, ν, H, hα, hα', hν, hν', hLoc⟩ :=
    localization_target T (3/4) (1/4) hT (by norm_num) (by norm_num)
  obtain ⟨N, hLoc'⟩ := hLoc 0 0
  obtain ⟨w₀, c, hw₀, hc, hc', hdep⟩ := bounded_head_gap T hT
  obtain ⟨w₁, hw₁, hind⟩ := prescribed_rank_failure T (3/5) hT (by norm_num)
  obtain ⟨C, hC, hC', hbase⟩ := head_base c hc hc' (H+1) (Nat.succ_pos _)
  refine ⟨α, ν, min (1/4) (min w₀ w₁), C, hα, hα', hν, hν', by positivity, hC, hC', ?_⟩
  filter_upwards [eventually_ge_atTop N, hdep H, hind H, hbase, eventually_bias_small T]
    with n hn hd hi hbound hb ρ δ hρ hρ' hT'
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρ'
  have hδ := hb δ hT'
  have hp := pos_nonneg (show ρ ≤ 1 by linarith) hδ
  have hm := neg_nonneg (show ρ ≤ 1 by linarith) hδ
  obtain ⟨E, hE, hrest⟩ := hLoc' n n hn le_rfl le_rfl ρ δ hρ hρ₁ hδ hT' ⊥ (by simp)
  let L (I : Finset (Fin n)) (x : Sample n n) := pairFree x ∧ ¬independentRows I x
  let R (I : Finset (Fin n)) (x : Sample n n) :=
    E I x ∧ independentRows I x ∧ ¬full (mat x)
  let A (I : Finset (Fin n)) (x : Sample n n) := L I x ∨ R I x
  have hA (I : Finset (Fin n)) (hI : I ∈ smallSubsets (H+1) n) :
      prob ρ (pos ρ δ) (neg ρ δ) (A I) ≤ c^n + (9/20 : ℝ)^n := by
    have hIH : I.card ≤ H := Nat.lt_succ_iff.mp ((mem_smallSubsets I).mp hI)
    refine (prob_or_le hρ hp hm (L I) (R I)).trans (add_le_add
      (hd ρ δ hρ (le_min_iff.mp hρ₂).1 hT' I hIH) ?_)
    refine (hi ρ δ hρ (le_min_iff.mp hρ₂).2 hT' I hIH (E I) (hE I hIH).2).trans ?_
    rw [show (9/20 : ℝ) = 3/4 * (3/5) by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right (hE I hIH).1 (by positivity)
  let B (x : Sample n n) := Compressible α ν ⊥ x ∧ ¬∃ I, I.card ≤ H ∧ E I x
  have hsplit (x : Sample n n) (hx : leftCompressed α ν x) :
      B x ∨ ∃ I ∈ smallSubsets (H+1) n, A I x := by
    by_cases he : ∃ I, I.card ≤ H ∧ E I x
    · obtain ⟨I, hI, heI⟩ := he
      refine Or.inr ⟨I, (mem_smallSubsets I).mpr (Nat.lt_succ_of_le hI), ?_⟩
      by_cases hr : independentRows I x
      · exact Or.inr ⟨heI, hr, hx.1⟩
      · exact Or.inl ⟨hx.2.1, hr⟩
    · exact Or.inl ⟨hx.2.2, he⟩
  refine (prob_mono hρ hp hm hsplit).trans ((prob_or_le hρ hp hm B _).trans
    (le_trans (add_le_add hrest ?_) hbound))
  refine (prob_exists_mem_le hρ hp hm _ A).trans ?_
  refine (sum_le_sum hA).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast smallSubsets_card_le (H+1) n

end FiniteMath.Boundary.Square
end
