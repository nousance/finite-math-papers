module

public import Review.ExpansionProof.Coarse

@[expose] public section

/-! # Coarse failure estimates with additional columns -/

noncomputable section
namespace FiniteMath.Boundary

open Filter

/-- Any full-row-rank submatrix obtained by retaining columns certifies full row rank. -/
theorem full_of_full_columns {n l k : ℕ} (A : ZMatrix n l) (s : Fin k → Fin l)
    (h : full (A.submatrix id s)) : full A := by
  intro u v huv
  apply h
  funext j
  exact congrFun huv (s j)

/-- A wide sample can fail full row rank only if its leading square fails.
The estimate is uniform over all column counts at least the row count. -/
theorem wide_failure_le_square {n l : ℕ} (hnl : n ≤ l) {r p b : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hsum : r + p + b = 1) :
    prob r p b (fun x : Sample n l => ¬ full (mat x)) ≤
      prob r p b (fun x : Sample n n => ¬ full (mat x)) := by
  let t : Fin n → Fin l := Fin.castLE hnl
  have ht : Function.Injective t := Fin.castLE_injective hnl
  rw [← prob_subSample hsum (Function.injective_id (α := Fin n)) ht
    (fun x : Sample n n => ¬ full (mat x))]
  exact prob_mono hr hp hb fun x hx h => hx (full_of_full_columns (mat x) t h)

/-- All fixed bases above one half hold uniformly over the longer dimension. -/
theorem wide_rank_failure_base (T c : ℝ) (hc : 1/2 < c) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ l : ℕ, n ≤ l → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ ^ 2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n l => ¬ full (mat x)) ≤ c ^ n := by
  obtain ⟨w, hw, h⟩ := rank_failure_base T c hc
  obtain ⟨N, hN⟩ := Review.ExpansionInput.bias_small T (1/2) (by norm_num)
  refine ⟨min w 1, lt_min hw zero_lt_one, ?_⟩
  filter_upwards [h, eventually_ge_atTop N] with n hn hn'
  intro l hnl ρ δ hρ hρ' hd
  obtain ⟨hρw, hρ1⟩ := le_min_iff.mp hρ'
  have hδ := hN n hn' δ hd
  exact (wide_failure_le_square hnl hρ (pos_nonneg hρ1 hδ) (neg_nonneg hρ1 hδ)
    (pos_neg_sum ρ δ)).trans (hn ρ δ hρ hρw hd)

end FiniteMath.Boundary
end
