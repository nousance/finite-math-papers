module

public import Review.BlocksErrorProof.Main
public import Review.LostStableProof.Final
public import Review.LostSharpProof.Sharp

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Laws on the simplex and laws on types without renaming -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Rates

variable {ι : Type*} [Fintype ι]

/-- The least mean distance over all couplings, for the maximum norm. -/
def wasserstein (μ ν : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨅ (π : Measure ((ι → ℝ) × (ι → ℝ))) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν),
    ∫⁻ z, edist z.1 z.2 ∂π

/-- The group that contains no renaming but the identity. -/
abbrev G0 (ι : Type*) [Fintype ι] : Subgroup (Equiv.Perm ι) := LostLabels.renamings (id : ι → ι)

theorem G0_one {σ : Equiv.Perm ι} (h : σ ∈ G0 ι) : σ = 1 := Equiv.ext fun i => h i

/-- The vector of a type. -/
def vec : LostTypes.Types (G0 ι) → (ι → ℝ) :=
  Quotient.lift (fun p : LostTypes.Simplex ι => p.1) (by
    rintro p q ⟨σ, hσ, h⟩
    rw [G0_one hσ] at h
    exact funext h)

theorem vec_type (p : LostTypes.Simplex ι) : vec (LostTypes.typeOf (G0 ι) p) = p.1 := rfl

theorem vec_injective : Function.Injective (vec (ι := ι)) := by
  intro s t h
  obtain ⟨p, rfl⟩ := LostTypes.typeOf_surjective _ s
  obtain ⟨q, rfl⟩ := LostTypes.typeOf_surjective _ t
  exact congrArg _ (Subtype.ext h)

theorem vec_continuous : Continuous (vec (ι := ι)) :=
  Continuous.quotient_lift LostTypes.coe_continuous _

theorem vec_embedding : MeasurableEmbedding (vec (ι := ι)) :=
  (vec_continuous.isClosedEmbedding vec_injective).measurableEmbedding

theorem vec_range : Set.range (vec (ι := ι)) = simplex ι := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨p, rfl⟩ := LostTypes.typeOf_surjective _ t
    exact p.2
  · exact fun h => ⟨LostTypes.typeOf _ ⟨p, h⟩, rfl⟩

theorem dist_vec (s t : LostTypes.Types (G0 ι)) :
    LostTypes.typeDist (G0 ι) s t = dist (vec s) (vec t) := by
  obtain ⟨p, rfl⟩ := LostTypes.typeOf_surjective _ s
  obtain ⟨q, rfl, e⟩ := LostTypes.typeDist_attained p t
  exact e

/-- Every law comes from a law on types. -/
theorem exists_down {μ : Measure (ι → ℝ)} (hμ : isLaw μ) :
    ∃ μ' : Measure (LostTypes.Types (G0 ι)), IsProbabilityMeasure μ' ∧ μ'.map vec = μ := by
  have e : (μ.comap vec).map vec = μ := by
    rw [vec_embedding.map_comap, vec_range]
    exact Measure.restrict_eq_self_of_ae_mem hμ.2
  refine ⟨μ.comap vec, ⟨?_⟩, e⟩
  have := hμ.1
  have h : ((μ.comap vec).map vec) Set.univ = 1 := by rw [e]; exact measure_univ
  rwa [Measure.map_apply vec_embedding.measurable MeasurableSet.univ, Set.preimage_univ] at h

theorem up_law (μ' : Measure (LostTypes.Types (G0 ι))) [IsProbabilityMeasure μ'] :
    isLaw (μ'.map vec) := by
  refine ⟨⟨by rw [Measure.map_apply vec_embedding.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_⟩
  rw [vec_embedding.ae_map_iff]
  exact .of_forall fun t => vec_range (ι := ι) ▸ Set.mem_range_self t

theorem down_atMost {h : ℕ} {μ' : Measure (LostTypes.Types (G0 ι))} (a : atMost h (μ'.map vec)) :
    LostPrinciple.atMost h μ' := by
  obtain ⟨s, hs, c⟩ := a
  rw [vec_embedding.ae_map_iff] at c
  refine ⟨s.preimage vec vec_injective.injOn, ?_, c.mono fun t ht => Finset.mem_preimage.mpr ht⟩
  exact (Finset.card_le_card_of_injOn vec (fun t ht => Finset.mem_preimage.mp ht)
    vec_injective.injOn).trans hs

theorem up_atMost {h : ℕ} {μ' : Measure (LostTypes.Types (G0 ι))} (a : LostPrinciple.atMost h μ') :
    atMost h (μ'.map vec) := by
  obtain ⟨s, hs, c⟩ := a
  refine ⟨s.image vec, Finset.card_image_le.trans hs, ?_⟩
  rw [vec_embedding.ae_map_iff]
  exact c.mono fun t ht => Finset.mem_image_of_mem _ ht

theorem wasserstein_eq (μ' ν' : Measure (LostTypes.Types (G0 ι))) :
    wasserstein (μ'.map vec) (ν'.map vec) = LostTypes.wasserstein (G0 ι) μ' ν' := by
  have me : MeasurableEmbedding (Prod.map (vec (ι := ι)) (vec (ι := ι))) :=
    vec_embedding.prodMap vec_embedding
  have cost : ∀ π : Measure (LostTypes.Types (G0 ι) × LostTypes.Types (G0 ι)),
      ∫⁻ z, edist z.1 z.2 ∂(π.map (Prod.map vec vec)) =
        ∫⁻ z, ENNReal.ofReal (LostTypes.typeDist (G0 ι) z.1 z.2) ∂π := by
    intro π
    rw [me.lintegral_map]
    refine lintegral_congr fun z => ?_
    rw [dist_vec, ← edist_dist]
    rfl
  have mf : Measurable (vec (ι := ι)) := vec_embedding.measurable
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun π hπ => ?_
    refine (iInf₂_le (π.map (Prod.map vec vec)) ⟨?_, ?_⟩).trans (cost π).le
    · rw [Measure.map_map measurable_fst me.measurable, ← hπ.1, Measure.map_map mf measurable_fst]
      rfl
    · rw [Measure.map_map measurable_snd me.measurable, ← hπ.2, Measure.map_map mf measurable_snd]
      rfl
  · refine le_iInf₂ fun π hπ => ?_
    have on1 : ∀ᵐ z ∂π, z.1 ∈ Set.range (vec (ι := ι)) := by
      refine ae_of_ae_map (p := fun x => x ∈ Set.range (vec (ι := ι))) measurable_fst.aemeasurable ?_
      rw [hπ.1, vec_embedding.ae_map_iff]
      exact .of_forall fun t => Set.mem_range_self t
    have on2 : ∀ᵐ z ∂π, z.2 ∈ Set.range (vec (ι := ι)) := by
      refine ae_of_ae_map (p := fun x => x ∈ Set.range (vec (ι := ι))) measurable_snd.aemeasurable ?_
      rw [hπ.2, vec_embedding.ae_map_iff]
      exact .of_forall fun t => Set.mem_range_self t
    have e : (π.comap (Prod.map vec vec)).map (Prod.map vec vec) = π := by
      rw [me.map_comap]
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [on1, on2] with z h1 h2
      rw [Set.range_prodMap]
      exact ⟨h1, h2⟩
    have back : ∀ ρ ρ' : Measure (LostTypes.Types (G0 ι)), ρ.map vec = ρ'.map vec → ρ = ρ' := by
      intro ρ ρ' h
      rw [← vec_embedding.comap_map ρ, ← vec_embedding.comap_map ρ', h]
    have := cost (π.comap (Prod.map vec vec))
    rw [e] at this
    rw [this]
    refine iInf₂_le (π.comap (Prod.map vec vec)) ⟨back _ _ ?_, back _ _ ?_⟩
    · rw [← hπ.1]
      conv_rhs => rw [← e]
      rw [Measure.map_map mf measurable_fst, Measure.map_map measurable_fst me.measurable]
      rfl
    · rw [← hπ.2]
      conv_rhs => rw [← e]
      rw [Measure.map_map mf measurable_snd, Measure.map_map measurable_snd me.measurable]
      rfl

theorem variation_eq (n : ℕ) (μ' ν' : Measure (LostTypes.Types (G0 ι))) [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν'] :
    LostTypes.variation (G0 ι) n μ' ν' = labelled n (μ'.map vec) (ν'.map vec) := by
  have h1 := LostTypes.sum_gap μ' ν' n
  have h2 := labelled_total (up_law μ') (up_law ν') n
  have c : Fintype.card (G0 ι) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨1, fun σ => Subtype.ext (G0_one σ.2)⟩
  have av : ∀ (x : Fin n → ι) (t : LostTypes.Types (G0 ι)),
      LostTypes.averageT (G0 ι) x t = mon (count x) (vec t) := by
    intro x t
    obtain ⟨p, rfl⟩ := LostTypes.typeOf_surjective _ t
    rw [vec_type, ← prod_count]
    rw [LostTypes.averageT, LostTypes.onTypes_apply, LostTypes.average]
    have : ∀ σ : G0 ι, σ = 1 := fun σ => Subtype.ext (G0_one σ.2)
    rw [Fintype.sum_eq_single (1 : G0 ι) fun σ h => absurd (this σ) h]
    rfl
  have g : ∀ x : Fin n → ι, LostTypes.gapOf μ' ν' x = moment (μ'.map vec) (ν'.map vec) (count x) := by
    intro x
    unfold LostTypes.gapOf moment gap
    rw [vec_embedding.integral_map, vec_embedding.integral_map]
    simp only [av]
  rw [c] at h1
  have : ∑ x : Fin n → ι, |LostTypes.gapOf μ' ν' x| = total (μ'.map vec) (ν'.map vec) n :=
    Finset.sum_congr rfl fun x _ => by rw [g]
  rw [this] at h1
  push_cast at h1
  linarith

end Rates
end ChangingBlocks
