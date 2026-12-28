module

public import Review.BlocksDesignProof.Balanced
public import Review.LostFitProof.Final

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The labelled estimator -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

theorem labelled_fin (k : ℕ) (hk : 2 ≤ k) : LabelledFit (Fin k) := by
  obtain ⟨C, hC⟩ := LostFit.one_estimator k hk
  refine ⟨fun h => max (C h) 0, fun h => le_max_right _ _, fun n N hn hN => ?_⟩
  obtain ⟨T, pT, hT⟩ := hC id n N hN
  let c (x : Fin n → Fin k) := Quotient.mk (LostTypes.reportSetoid (G0 (Fin k)) n) x
  refine ⟨fun d => (T fun j => c (d j)).map vec, fun d => ?_, fun d e h => ?_, fun h h1 h2 μ lμ aμ => ?_⟩
  · have := pT fun j => c (d j)
    exact up_law _
  · have : (fun j => c (d j)) = fun j => c (e j) :=
      funext fun j => Quotient.sound ((alike_iff _ _).mpr (h j))
    simp only [this]
  · obtain ⟨μ', pμ, rfl⟩ := exists_down lμ
    have l := hT h h1 (by rw [largest_id (by omega), one_mul]; exact h2) μ' ⟨pμ, down_atMost aμ⟩
    rw [largest_id (by omega)] at l
    have key := fiber_sum (J := Fin N)
      (fun x => Quotient.mk (LostTypes.reportSetoid (G0 (Fin k)) n) x) (one_nonneg lμ) fun d =>
      LostTypes.wasserstein (G0 (Fin k)) (T d) μ'
    simp only [chance_class] at key
    calc _ = ∑ y : Fin N → Fin n → Fin k, ENNReal.ofReal (∏ j, one (μ'.map vec) (y j)) *
          LostTypes.wasserstein (G0 (Fin k)) (T fun j => c (y j)) μ' :=
          Finset.sum_congr rfl fun y _ => by rw [wasserstein_eq]; rfl
      _ ≤ _ := key.trans_le (l.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (rate_nonneg _ _ _ _))))

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- Renaming the slots. -/
def rename (e : κ ≃ κ') (p : κ' → ℝ) : κ → ℝ := fun i => p (e i)

theorem rename_measurable (e : κ ≃ κ') : Measurable (rename e) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)

theorem rename_simplex (e : κ ≃ κ') {p : κ' → ℝ} (hp : p ∈ simplex κ') : rename e p ∈ simplex κ :=
  ⟨fun i => hp.1 _, (Equiv.sum_comp e p).trans hp.2⟩

theorem rename_law (e : κ ≃ κ') {μ : Measure (κ' → ℝ)} (hμ : isLaw μ) : isLaw (μ.map (rename e)) := by
  have := hμ.1
  refine ⟨⟨by rw [Measure.map_apply (rename_measurable e) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩, ?_⟩
  refine (ae_map_iff (p := fun q => q ∈ simplex κ) (rename_measurable e).aemeasurable (by
    rw [← Rates.vec_range]; exact Rates.vec_embedding.measurableSet_range)).mpr ?_
  exact hμ.2.mono fun p hp => rename_simplex e hp

theorem rename_atMost (e : κ ≃ κ') {μ : Measure (κ' → ℝ)} {h : ℕ} (a : atMost h μ) :
    atMost h (μ.map (rename e)) := by
  obtain ⟨s, hs, c⟩ := a
  refine ⟨s.image (rename e), Finset.card_image_le.trans hs, ?_⟩
  exact (ae_map_iff (p := fun q => q ∈ s.image (rename e)) (rename_measurable e).aemeasurable
    (s.image (rename e)).measurableSet).mpr (c.mono fun p hp => Finset.mem_image_of_mem _ hp)

theorem rename_wasserstein (e : κ ≃ κ') (μ ν : Measure (κ' → ℝ)) :
    wasserstein (μ.map (rename e)) (ν.map (rename e)) ≤ wasserstein μ ν := by
  refine le_iInf₂ fun π hπ => ?_
  have me := rename_measurable e
  refine (iInf₂_le (π.map (Prod.map (rename e) (rename e))) ⟨?_, ?_⟩).trans ?_
  · rw [lintegral_map measurable_edist (me.prodMap me)]
    refine lintegral_mono fun z => ?_
    exact edist_pi_le_iff.mpr fun i => edist_le_pi_edist z.1 z.2 (e i)
  · rw [Measure.map_map measurable_fst (me.prodMap me), ← hπ.1, Measure.map_map me measurable_fst]; rfl
  · rw [Measure.map_map measurable_snd (me.prodMap me), ← hπ.2, Measure.map_map me measurable_snd]; rfl

theorem labelled_rename (e : κ ≃ κ') (h : LabelledFit κ') : LabelledFit κ := by
  obtain ⟨C, C0, hC⟩ := h
  refine ⟨C, C0, fun n N hn hN => ?_⟩
  obtain ⟨T, lT, rT, hT⟩ := hC n N hn hN
  have cnt (x : Fin n → κ) (i : κ') : count (fun t => e (x t)) i = count x (e.symm i) := by
    unfold count
    congr 1
    ext t
    simp [Equiv.eq_symm_apply]
  refine ⟨fun d => (T fun j t => e (d j t)).map (rename e), fun d => rename_law e (lT _),
    fun d d' h => congrArg (fun ν => ν.map (rename e)) (rT _ _ fun j i => by rw [cnt, cnt]; exact h j _),
    fun h h1 h2 μ lμ aμ => ?_⟩
  set μ' := μ.map (rename e.symm) with hμ'
  have lμ' := rename_law e.symm lμ
  have back : μ'.map (rename e) = μ := by
    rw [hμ', Measure.map_map (rename_measurable e) (rename_measurable e.symm)]
    have : rename e ∘ rename e.symm = id := by funext p i; simp [rename]
    rw [this, Measure.map_id]
  have on (x : Fin n → κ) : one μ' (fun t => e (x t)) = one μ x := by
    rw [one, hμ', integral_map (rename_measurable e.symm).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), one]
    simp [rename]
  let E : (Fin N → Fin n → κ) ≃ (Fin N → Fin n → κ') :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) e)
  refine le_trans ?_ (hT h h1 h2 μ' lμ' (rename_atMost e.symm aμ))
  rw [← Equiv.sum_comp E]
  refine Finset.sum_le_sum fun d _ => ?_
  have e1 : LostSample.draws (one μ') (E d) = LostSample.draws (one μ) d :=
    Finset.prod_congr rfl fun j _ => on (d j)
  rw [e1]
  refine mul_le_mul_right ?_ _
  conv_lhs => rw [← back]
  exact rename_wasserstein e _ _

theorem labelled {ι : Type*} [Fintype ι] {b : ℕ} (hm : b < Fintype.card ι)
    (B : {B : Finset ι // B.card = b}) : LabelledFit (Option {i // i ∉ B.1}) := by
  have c : 2 ≤ Fintype.card (Option {i // i ∉ B.1}) := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, B.2]
    omega
  exact labelled_rename (Fintype.equivFin _) (labelled_fin _ c)

end Design
end ChangingBlocks
