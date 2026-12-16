module

public import Mathlib.Probability.UniformOn

@[expose] public section

/-!
# Product distributions on a finite subset of the reals

This module is independent of the matrix proof. The ambient sample space
is real-valued. A finite set of mass one can contain zero-weight points.
We remove those points before using a strictly positive weighted theorem.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace JSSClient

def FiniteLaw (μ : Measure ℝ) : Prop :=
  ∃ S : Finset ℝ, μ.real (S : Set ℝ) = 1

section Atoms

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type} {a : ι → Ω}

lemma atom_sum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : Function.Injective a) (s : Finset ι) :
    μ.real (a '' (s : Set ι)) = ∑ i ∈ s, μ.real {a i} := by
  have hu : a '' (s : Set ι) = ⋃ i ∈ s, ({a i} : Set Ω) := by
    ext ω
    simp [eq_comm]
  have hd : (s : Set ι).PairwiseDisjoint (fun i => ({a i} : Set Ω)) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr (ha.ne h)
  rw [hu, Measure.real_def, measure_biUnion_finset hd (fun i _ => measurableSet_singleton (a i)),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

variable [Fintype ι]

lemma ae_on_support (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1)
    (E : Set Ω) : E =ᵐ[μ] (E ∩ Set.range a : Set Ω) := by
  have hmass : μ.real (Set.range a) = 1 := by
    simpa [hs] using atom_sum μ ha univ
  have hfull : μ (Set.range a)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (Set.finite_range a).measurableSet).mpr
      ((ENNReal.toReal_eq_one_iff _).mp hmass)
  have hm : ∀ᵐ ω ∂μ, ω ∈ Set.range a := ae_iff.mpr hfull
  filter_upwards [hm] with ω hω
  simp [hω]

lemma nullMeasurable_event (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1)
    (E : Set Ω) : NullMeasurableSet E μ :=
  ((Set.finite_range a).inter_of_right E).measurableSet.nullMeasurableSet.congr
    (ae_on_support ha hs E).symm

lemma real_event (ha : Function.Injective a) (hs : ∑ i, μ.real {a i} = 1)
    (E : Set Ω) :
    μ.real E = ∑ i, if a i ∈ E then μ.real {a i} else 0 := by
  have hi : E ∩ Set.range a = a '' ((univ.filter fun i => a i ∈ E : Finset ι) : Set ι) := by
    ext ω
    constructor
    · rintro ⟨h, i, rfl⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨(mem_filter.mp h).2,i,rfl⟩
  calc
    _ = μ.real (E ∩ Set.range a) := congrArg ENNReal.toReal (measure_congr (ae_on_support ha hs E))
    _ = _ := by rw [hi, atom_sum μ ha, Finset.sum_filter]

end Atoms

theorem enumerate {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : FiniteLaw μ) :
    ∃ S : Finset ℝ, (∀ i : ↥S, 0 < μ.real {i.val}) ∧ (∑ i : ↥S, μ.real {i.val}) = 1 := by
  obtain ⟨s,hs⟩ := h
  let S := s.filter fun x => 0 < μ.real {x}
  refine ⟨S,fun i => (mem_filter.mp i.property).2,?_⟩
  calc
    _ = ∑ i ∈ S, μ.real {i} := S.sum_attach (fun x => μ.real {x})
    _ = ∑ i ∈ s, μ.real {i} := sum_filter_of_ne fun _ _ hne =>
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    _ = 1 := by
      simpa using (atom_sum μ Function.injective_id s).symm.trans (by simpa using hs)

section Product

variable (I : Type) [Fintype I]

def draw (μ : Measure ℝ) : Measure (I → ℝ) := Measure.pi fun _ : I => μ

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance probability_draw : IsProbabilityMeasure (draw I μ) := by
  unfold draw
  infer_instance

/-- Joint probabilities of every finite rectangle of coordinate events. -/
lemma cylinder (S : Finset I) (U : I → Set ℝ) :
    (draw I μ).real {x | ∀ i ∈ S, x i ∈ U i} = ∏ i ∈ S, μ.real (U i) := by
  change (draw I μ).real ((S : Set I).pi U) = _
  rw [draw, Measure.real_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  rfl

lemma point (x : I → ℝ) :
    (draw I μ).real {x} = ∏ i, μ.real {x i} := by
  rw [draw, Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

variable {μ} {ι : Type} [Fintype ι] {a : ι → ℝ}

def word (a : ι → ℝ) (x : I → ι) : I → ℝ := fun i => a (x i)

omit [Fintype I] [Fintype ι] in
lemma word_inj (ha : Function.Injective a) : Function.Injective (word I a) :=
  fun _ _ he => funext fun i => ha (congrFun he i)

lemma word_sum [DecidableEq I] (hs : ∑ i, μ.real {a i} = 1) :
    (∑ x : I → ι, (draw I μ).real {word I a x}) = 1 := by
  simp only [point, word]
  rw [← Fintype.prod_sum (fun (_ : I) (x : ι) => μ.real {a x})]
  simp [hs]

lemma word_probability [DecidableEq I] (ha : Function.Injective a)
    (hs : ∑ i, μ.real {a i} = 1) (E : Set (I → ℝ)) :
    (draw I μ).real E =
      ∑ x : I → ι, if word I a x ∈ E then ∏ i, μ.real {a (x i)} else 0 := by
  rw [real_event (word_inj I ha) (word_sum I hs)]
  simp only [point, word]

end Product

end JSSClient
