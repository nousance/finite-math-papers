module

public import Review.ExpansionProof.LocalPivot
public import Review.ExpansionProof.LocalProbPredict
public import Review.ExpansionProof.LocalProbRates

@[expose] public section

/-!
# Bounded row defects in the retained array

Keep the support budget fixed while removing a predicted row. Any such
deletion decreases the defect of a given witness by at most one. Thus
the same table argument can be used once for each unit of defect, paying
one largest entry atom per column each time.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Filter Finset Module
open scoped Classical

variable {m l S d : ℕ}

private def headDefect (d S : ℕ) (x : Sample m l) : Prop :=
  ∃ I : Finset (Fin m), I.card ≤ S ∧ finrank ℝ (localSpan x I) + d ≤ I.card

private theorem head_drop {x : Sample (m+1) l} (h : headDefect (d+1) S x)
    (i : Fin (m+1)) : headDefect d S (dropRow i x) := by
  obtain ⟨I, hI, hd⟩ := h
  let J := univ.filter fun j => i.succAbove j ∈ I
  have he : J.image i.succAbove = I.erase i := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      exact mem_erase.mpr ⟨Fin.succAbove_ne i j, (mem_filter.mp hj).2⟩
    · intro hk
      obtain ⟨hne, hk⟩ := mem_erase.mp hk
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
  have hc : J.card = (I.erase i).card := by
    rw [← he, card_image_of_injective _ Fin.succAbove_right_injective]
  refine ⟨J, hc.trans_le ((card_le_card (erase_subset _ _)).trans hI), ?_⟩
  rw [localSpan_drop, he, hc]
  have hle : localSpan x (I.erase i) ≤ localSpan x I :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (erase_subset _ _)))
  have hr := Submodule.finrank_mono hle
  by_cases hi : i ∈ I
  · have := card_erase_add_one hi
    omega
  · rw [erase_eq_of_notMem hi]
    omega

private theorem head_predict {x : Sample (m+1) l} (h : headDefect (d+1) S x) :
    ∃ (i : Fin (m+1)) (w : Fin S → Fin (m+1)) (f : Word S → Fin 3),
      headDefect d S (dropRow i x) ∧ transpose x i = forecast i w f (dropRow i x) := by
  have h₁ : rowLocal 1 S x := by
    obtain ⟨I, hI, hd⟩ := h
    exact (rowLocal_iff_finrank x).mpr ⟨I, by simpa using hI, by omega⟩
  obtain ⟨i, I, hI, hi, hp⟩ := local_pivot h₁
  obtain ⟨w, f, hf⟩ := local_forecast (show I.card ≤ S by omega) hi hp
  exact ⟨i, w, f, head_drop h i, hf⟩

private theorem head_rate (d S : ℕ) (T c : ℝ) (hc : (1/2:ℝ)^d < c) :
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/2 → (t:ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (headDefect (m := t+d) (l := t) d S) ≤ c^t := by
  induction d generalizing c with
  | zero =>
    rw [pow_zero] at hc
    filter_upwards [LocalProb.eventually_entry_bound T (q := 1) (by norm_num)]
      with t ht ρ δ hr hr' hd
    obtain ⟨hp, hn, _⟩ := ht ρ δ hr hr' hd
    exact (prob_le_one hr hp hn (pos_neg_sum _ _) _).trans (one_le_pow₀ hc.le)
  | succ d ih =>
    rw [pow_succ] at hc
    obtain ⟨b, hb, hbc⟩ := exists_between (by linarith : (1/2:ℝ)^d < 2*c)
    have hb₀ : 0 < b := lt_trans (by positivity) hb
    obtain ⟨q, hq, hq'⟩ := exists_between
      (lt_min (by norm_num : (1/2:ℝ) < 1) ((lt_div_iff₀ hb₀).mpr (by linarith : (1/2:ℝ)*b < c)))
    obtain ⟨hq₁, hg⟩ := lt_min_iff.mp hq'
    have hq₀ : 0 ≤ q := by linarith
    filter_upwards [ih b hb, LocalProb.eventually_entry_bound T hq,
      LocalProb.eventually_forecast_bound hq₀ hq₁.le hb₀.le
        ((lt_div_iff₀ hb₀).mp hg) (d+1) 0 S] with t ht hbias hpoly ρ δ hr hr' hd
    obtain ⟨hp, hn, hentry⟩ := hbias ρ δ hr hr' hd
    refine (prob_mono hr hp hn (fun x hx => head_predict hx)).trans
      ((LocalProb.prob_forecast_le hr hp hn hentry S (headDefect d S)).trans ?_)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ht ρ δ hr hr' hd) (pow_nonneg hq₀ _))
      (by positivity)).trans hpoly

/-- The complete local defect pays any fixed exponential base above 2^(-a).
The allowed density window does not shrink with the support cutoff. -/
theorem row_local_bound (a s : ℕ) (T c : ℝ) (hc : (1/2:ℝ)^a < c) :
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/2 → (t:ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (rowLocal a s (m := t+a) (l := t)) ≤ c^t := by
  filter_upwards [head_rate a (a*s) T c hc] with t ht ρ δ hr hr' hd
  rw [prob_congr (fun x => rowLocal_iff_finrank x)]
  exact ht ρ δ hr hr' hd

/-- Exponential decay of bounded row defects in a retained (t+a) × t sample. -/
theorem row_local_rate (a s : ℕ) (ha : 0 < a) (T : ℝ) (hT : 0 ≤ T) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < ε ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (rowLocal a s (m := t+a) (l := t)) ≤ γ^t := by
  have hc : (1/2:ℝ)^a < 3/4 := lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ a from ha)) (by norm_num)
  refine ⟨3/4, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  simpa only [max_eq_left hT] using row_local_bound a s (max T 0) (3/4) hc

end FiniteMath.Boundary.OneSide
end
