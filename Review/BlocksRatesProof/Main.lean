module

public import Review.BlocksRatesProof.Bridge

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Distances of mixtures from distances of reports -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Rates

variable {ι : Type*} [Fintype ι]

theorem largest_one {κ : Type*} [Fintype κ] (i : κ) : LostLabels.largest (id : κ → κ) = 1 := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · exact Finset.card_le_one.mpr fun a ha c hc =>
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm
  · refine le_trans ?_ (LostLabels.block_le id i)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem largest_id {m : ℕ} (hm : 0 < m) : LostLabels.largest (id : Fin m → Fin m) = 1 :=
  largest_one ⟨0, hm⟩

theorem mono_kind {R : Kind ι} (hR : R = lost ∨ R = pooled) : Drops R := by
  rcases hR with rfl | rfl
  · exact lost_drops
  · exact pooled_drops

theorem kept_kind {R : Kind ι} (hR : R = lost ∨ R = pooled) :
    ∀ (B : Finset ι) (n : ℕ) (x y : Fin n → ι), kept B n x y → R B n x y := by
  rcases hR with rfl | rfl
  · exact fun _ _ _ _ => lost_of_kept
  · exact kept_pooled

theorem rates_two (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound m b) : ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n, 2*h-1 ≤ n → ∀ μ ν : Measure (Fin m → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        wasserstein μ ν ≤ ENNReal.ofReal (C * worst R b n μ ν ^ (1/((2*h-1 : ℕ):ℝ))) := by
  obtain ⟨C, hC, _⟩ := comparison (ι := Fin m) b hb (by rwa [Fintype.card_fin]) h h0
    (by rwa [Fintype.card_fin]) (2*h-1)
  obtain ⟨K, hK⟩ := LostTypes.stable_one m h (by omega) h0
  refine ⟨max K 0 * max C 0 ^ (1/((2*h-1 : ℕ):ℝ)), fun R hR n hn μ ν hμ hν aμ aν => ?_⟩
  obtain ⟨μ', pμ, rfl⟩ := exists_down hμ
  obtain ⟨ν', pν, rfl⟩ := exists_down hν
  have k := hK id (2*h-1) (by rw [largest_id (by omega), one_mul]) μ' ν' _ pμ pν (down_atMost aμ)
    (down_atMost aν) le_rfl
  rw [largest_id (by omega), one_mul] at k
  rw [wasserstein_eq]
  refine k.trans (ENNReal.ofReal_le_ofReal ?_)
  have l0 : 0 ≤ labelled (2*h-1) (μ'.map vec) (ν'.map vec) := distance_nonneg _ _ _
  have w0 : 0 ≤ worst R b n (μ'.map vec) (ν'.map vec) := worst_nonneg _ _ _
  have cmp : labelled (2*h-1) (μ'.map vec) (ν'.map vec) ≤
      C * worst R b (2*h-1) (μ'.map vec) (ν'.map vec) := by
    have := hC le_rfl _ _ hμ hν aμ aν
    rcases hR with rfl | rfl
    · exact this.1
    · exact this.2
  have le : labelled (2*h-1) (μ'.map vec) (ν'.map vec) ≤
      max C 0 * worst R b n (μ'.map vec) (ν'.map vec) := by
    refine cmp.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (worst_nonneg _ _ _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (worst_mono (mono_kind hR) hμ hν b hn) (le_max_right _ _)
  rw [variation_eq, mul_assoc, ← Real.mul_rpow (le_max_right _ _) w0]
  exact (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg l0 _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow l0 le (by positivity)) (le_max_right _ _))

theorem rates_any (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound m b) : ∃ C : ℝ, ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ n, 2*h ≤ n → ∀ μ ν : Measure (Fin m → ℝ), isLaw μ → isLaw ν → atMost h μ →
        wasserstein μ ν ≤ ENNReal.ofReal (C * worst R b n μ ν ^ (1/((2*h : ℕ):ℝ))) := by
  obtain ⟨C, _, hC⟩ := comparison (ι := Fin m) b hb (by rwa [Fintype.card_fin]) h h0
    (by rwa [Fintype.card_fin]) (2*h)
  obtain ⟨K, hK⟩ := LostTypes.stable_any m h (by omega) h0
  refine ⟨max K 0 * max C 0 ^ (1/((2*h : ℕ):ℝ)), fun R hR n hn μ ν hμ hν aμ => ?_⟩
  obtain ⟨μ', pμ, rfl⟩ := exists_down hμ
  obtain ⟨ν', pν, rfl⟩ := exists_down hν
  have k := hK id (2*h) (by rw [largest_id (by omega), one_mul]) μ' ν' _ pμ pν (down_atMost aμ) le_rfl
  rw [largest_id (by omega), one_mul] at k
  rw [wasserstein_eq]
  refine k.trans (ENNReal.ofReal_le_ofReal ?_)
  have l0 : 0 ≤ labelled (2*h) (μ'.map vec) (ν'.map vec) := distance_nonneg _ _ _
  have w0 : 0 ≤ worst R b n (μ'.map vec) (ν'.map vec) := worst_nonneg _ _ _
  have cmp : labelled (2*h) (μ'.map vec) (ν'.map vec) ≤
      C * worst R b (2*h) (μ'.map vec) (ν'.map vec) := by
    have := hC le_rfl _ _ hμ hν aμ
    rcases hR with rfl | rfl
    · exact this.1
    · exact this.2
  have le : labelled (2*h) (μ'.map vec) (ν'.map vec) ≤
      max C 0 * worst R b n (μ'.map vec) (ν'.map vec) := by
    refine cmp.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (worst_nonneg _ _ _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (worst_mono (mono_kind hR) hμ hν b hn) (le_max_right _ _)
  rw [variation_eq, mul_assoc, ← Real.mul_rpow (le_max_right _ _) w0]
  exact (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg l0 _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow l0 le (by positivity)) (le_max_right _ _))

theorem rates_sharp (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (h0 : 1 ≤ h) (n : ℕ)
    (hn : 1 ≤ n) : ∃ c : ℝ, 0 < c ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∃ μ ν : Measure (Fin m → ℝ), isLaw μ ∧ isLaw ν ∧ atMost h μ ∧ atMost h ν ∧
          worst R b n μ ν ≤ ε ∧ ENNReal.ofReal (c * ε ^ (1/((2*h-1 : ℕ):ℝ))) ≤ wasserstein μ ν) ∧
        ∃ μ ν : Measure (Fin m → ℝ), isLaw μ ∧ isLaw ν ∧ atMost h μ ∧ atMost (h+1) ν ∧
          worst R b n μ ν ≤ ε ∧ ENNReal.ofReal (c * ε ^ (1/((2*h : ℕ):ℝ))) ≤ wasserstein μ ν := by
  obtain ⟨a, a0, ha⟩ := LostSharp.stable_sharp 1 h le_rfl h0
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨a * (n:ℝ)^(-(1/2:ℝ)), mul_pos a0 (Real.rpow_pos_of_pos n0 _), fun R hR ε e0 e1 => ?_⟩
  obtain ⟨h1, h2⟩ := ha m (by omega) id (largest_id (by omega)) n ε hn e0 e1
  have most : ∀ {k : ℕ} {μ : Measure (LostTypes.Types (G0 (Fin m)))}, LostSharp.types k μ →
      LostPrinciple.atMost k μ := fun ⟨s, hs, c, _⟩ => ⟨s, hs.le, c⟩
  constructor
  · obtain ⟨μ, ν, pμ, pν, tμ, tν, v, w⟩ := h1
    refine ⟨μ.map vec, ν.map vec, up_law μ, up_law ν, up_atMost (most tμ), up_atMost (most tν), ?_, ?_⟩
    · rw [variation_eq] at v
      exact (worst_le_labelled (kept_kind hR) b n).trans v
    · rw [wasserstein_eq]; rw [one_mul] at w; exact w
  · obtain ⟨μ, ν, pμ, pν, tμ, tν, v, w⟩ := h2
    refine ⟨μ.map vec, ν.map vec, up_law μ, up_law ν, up_atMost (most tμ), up_atMost (most tν), ?_, ?_⟩
    · rw [variation_eq] at v
      exact (worst_le_labelled (kept_kind hR) b n).trans v
    · rw [wasserstein_eq]; rw [one_mul] at w; exact w

end Rates
end ChangingBlocks
