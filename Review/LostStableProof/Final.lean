module

public import Review.LostStableProof.StableAny

@[expose] public section

/-!
# One constant for all block structures
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostTypes

theorem largest_pos {ι κ : Type*} [Fintype ι] (c : ι → κ) (i : ι) : 0 < LostLabels.largest c :=
  (Finset.card_pos.mpr ⟨i, by simp [LostLabels.block]⟩).trans_le (LostLabels.block_le c i)

theorem roots {ι κ : Type*} [Fintype ι] (c : ι → κ) (p q : Simplex ι) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ i j, 1 ≤ j → j ≤ (LostLabels.block c i).card →
      |LostStable.esymm (LostLabels.block c i) j p.1 - LostStable.esymm (LostLabels.block c i) j q.1| ≤ η) :
    typeDist (LostLabels.renamings c) (typeOf _ p) (typeOf _ q) ≤
      4 * LostLabels.largest c * η^(1/(LostLabels.largest c:ℝ)) := by
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra k
    rw [not_nonempty_iff] at k
    have := p.2.2
    simp at this
  exact roots_bound (largest_pos c i) p q hη h

theorem stable_one (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), LostLabels.largest c * (2*h-1) ≤ n →
      ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (ε : ℝ),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        LostPrinciple.atMost h μ → LostPrinciple.atMost h ν → variation _ n μ ν ≤ ε →
        wasserstein _ μ ν ≤ ENNReal.ofReal (C * ε^(1/((LostLabels.largest c * (2*h-1) : ℕ) : ℝ))) := by
  choose C C0 hC using fun c : Fin m → Fin m =>
    stable_bounded (c := c) (largest_pos c ⟨0, by omega⟩) hh
  refine ⟨∑ c, C c, fun c n hn μ ν ε pμ pν aμ aν hε => ?_⟩
  refine (hC c n μ ν ε hn pμ pν aμ aν hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have var0 : 0 ≤ variation (LostLabels.renamings c) n μ ν :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun c _ => C0 c) (Finset.mem_univ c))
    (Real.rpow_nonneg (var0.trans hε) _)

theorem stable_any (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ (c : Fin m → Fin m) (n : ℕ), LostLabels.largest c * (2*h) ≤ n →
      ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (ε : ℝ),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        LostPrinciple.atMost h μ → variation _ n μ ν ≤ ε →
        wasserstein _ μ ν ≤ ENNReal.ofReal (C * ε^(1/((LostLabels.largest c * (2*h) : ℕ) : ℝ))) := by
  choose C C0 hC using fun c : Fin m → Fin m =>
    stable_any_pos (c := c) (largest_pos c ⟨0, by omega⟩) hh
  refine ⟨∑ c, C c, fun c n hn μ ν ε pμ pν aμ hε => ?_⟩
  have var0 : 0 ≤ variation (LostLabels.renamings c) n μ ν :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have ε0 := var0.trans hε
  have pos (x : ℝ) (hx : ε < x) : wasserstein _ μ ν ≤
      ENNReal.ofReal ((∑ c, C c) * x^(1/((LostLabels.largest c * (2*h) : ℕ) : ℝ))) := by
    refine (hC c n μ ν x (ε0.trans_lt hx) hn pμ pν aμ (hε.trans hx.le)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun c _ => C0 c) (Finset.mem_univ c))
      (Real.rpow_nonneg (ε0.trans hx.le) _)
  have cont : Continuous fun x : ℝ =>
      ENNReal.ofReal ((∑ c, C c) * x^(1/((LostLabels.largest c * (2*h) : ℕ) : ℝ))) :=
    ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).const_mul _)
  refine ge_of_tendsto (cont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi ε))) ?_
  exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => pos x hx

end LostTypes
