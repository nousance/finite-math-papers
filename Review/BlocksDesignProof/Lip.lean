module

public import Review.BlocksFitProof.Main
public import Review.BlocksTransferProof.Main

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Means of Lipschitz functions instead of couplings -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates

variable {ι : Type*} [Fintype ι]

/-- The means of every function with Lipschitz constant one differ by at most r. -/
def near (μ ν : Measure (ι → ℝ)) (r : ℝ) : Prop :=
  ∀ φ : (ι → ℝ) → ℝ, (∀ x y, |φ x - φ y| ≤ dist x y) → |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ r

theorem near.nonneg {μ ν : Measure (ι → ℝ)} {r : ℝ} (h : near μ ν r) : 0 ≤ r := by
  have := h (fun _ => 0) (by simp)
  simpa using this

theorem near.mono {μ ν : Measure (ι → ℝ)} {r r' : ℝ} (h : near μ ν r) (l : r ≤ r') : near μ ν r' :=
  fun φ hφ => (h φ hφ).trans l

theorem near.symm {μ ν : Measure (ι → ℝ)} {r : ℝ} (h : near μ ν r) : near ν μ r := fun φ hφ => by
  rw [abs_sub_comm]; exact h φ hφ

theorem near.trans {μ ν ρ : Measure (ι → ℝ)} {r r' : ℝ} (h : near μ ν r) (h' : near ν ρ r') :
    near μ ρ (r+r') := fun φ hφ =>
  (abs_sub_le _ (∫ x, φ x ∂ν) _).trans (add_le_add (h φ hφ) (h' φ hφ))

theorem lip_continuous {φ : (ι → ℝ) → ℝ} (h : ∀ x y, |φ x - φ y| ≤ dist x y) : Continuous φ := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have c : Continuous fun y : ι → ℝ => dist y x := continuous_id.dist continuous_const
  have c0 := c.tendsto x
  rw [dist_self] at c0
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x) c0

theorem near_of_wasserstein {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν) :
    near μ ν (wasserstein μ ν).toReal := by
  intro φ hφ
  have cφ := lip_continuous hφ
  have top : wasserstein μ ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Fit.wasserstein_le_one hμ hν)
  rw [← ENNReal.ofReal_le_iff_le_toReal top]
  refine le_iInf₂ fun π hπ => ?_
  have i1 : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => φ z.1) π := by
    have := hμ.integrable cφ
    rw [← hπ.1] at this
    exact this.comp_measurable measurable_fst
  have i2 : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => φ z.2) π := by
    have := hν.integrable cφ
    rw [← hπ.2] at this
    exact this.comp_measurable measurable_snd
  have e1 : ∫ t, φ t ∂μ = ∫ z, φ z.1 ∂π := by
    rw [← hπ.1, integral_map measurable_fst.aemeasurable cφ.measurable.aestronglyMeasurable]
  have e2 : ∫ t, φ t ∂ν = ∫ z, φ z.2 ∂π := by
    rw [← hπ.2, integral_map measurable_snd.aemeasurable cφ.measurable.aestronglyMeasurable]
  rw [e1, e2, ← integral_sub i1 i2]
  refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)).trans ?_
  have i3 : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => |φ z.1 - φ z.2|) π := (i1.sub i2).abs
  rw [ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun z => abs_nonneg _)]
  refine lintegral_mono fun z => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hφ _ _)

/-- For laws on finitely many points the means of Lipschitz functions bound the distance. -/
theorem wasserstein_of_near {μ ν : Measure (ι → ℝ)} (pμ : IsProbabilityMeasure μ)
    (pν : IsProbabilityMeasure ν) {Z : Finset (ι → ℝ)} (cμ : ∀ᵐ x ∂μ, x ∈ Z) (cν : ∀ᵐ x ∂ν, x ∈ Z)
    {s : ℕ} (hs : Z.card ≤ s) {r : ℝ} (h : near μ ν r) :
    wasserstein μ ν ≤ ENNReal.ofReal (s * r) := by
  have r0 := h.nonneg
  have mass (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (A : Finset (ι → ℝ)) :
      ∑ x ∈ A, ρ.real {x} = ρ.real A := sum_measureReal_singleton A
  have all (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (c : ∀ᵐ x ∂ρ, x ∈ Z) :
      ∑ x ∈ Z, ρ.real {x} = 1 := by
    rw [mass, Measure.real, (prob_compl_eq_zero_iff Z.measurableSet).mp c]; rfl
  have ne : Z.Nonempty := by
    by_contra k
    rw [Finset.not_nonempty_iff_eq_empty] at k
    have := all μ cμ
    rw [k] at this; simp at this
  have bal : LostStable.Balanced dist Z (fun z => μ.real {z}) (fun z => ν.real {z}) r := by
    intro A hA n1 _ g g0 far
    let φ : (ι → ℝ) → ℝ := fun x => min g (A.inf' n1 fun a => dist x a)
    have lip : ∀ x y, |φ x - φ y| ≤ dist x y := by
      have one : ∀ x y, φ x - φ y ≤ dist x y := by
        intro x y
        obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_inf' n1 fun a => dist y a
        have l1 : φ x ≤ dist x a := (min_le_right _ _).trans (Finset.inf'_le _ ha)
        have l2 : φ x ≤ g := min_le_left _ _
        have l3 := dist_triangle x y a
        have l4 : φ y = min g (dist y a) := by simp only [φ, e]
        rcases min_cases g (dist y a) with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [l4, k]
        · linarith [dist_nonneg (x := x) (y := y)]
        · linarith
      intro x y
      refine abs_le.mpr ⟨?_, one x y⟩
      have := one y x
      rw [dist_comm] at this; linarith
    have val (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (c : ∀ᵐ x ∂ρ, x ∈ Z) :
        ∫ x, φ x ∂ρ = g - g * ρ.real A := by
      have e : φ =ᵐ[ρ] fun x => g - g * (A : Set (ι → ℝ)).indicator 1 x := by
        filter_upwards [c] with x hx
        by_cases k : x ∈ A
        · have : (A.inf' n1 fun a => dist x a) = 0 := le_antisymm
            ((Finset.inf'_le _ k).trans (dist_self x).le) (Finset.le_inf' _ _ fun _ _ => dist_nonneg)
          simp [φ, this, k, g0]
        · have : g ≤ A.inf' n1 fun a => dist x a := Finset.le_inf' _ _ fun a ha => by
            rw [dist_comm]; exact far a ha x (by convert Finset.mem_sdiff.mpr ⟨hx, k⟩)
          simp [φ, this, k]
      have i4 : Integrable (fun x => g * (A : Set (ι → ℝ)).indicator (1 : (ι → ℝ) → ℝ) x) ρ :=
        ((integrable_const (1:ℝ)).indicator A.measurableSet).const_mul _
      rw [integral_congr_ae e, integral_sub (integrable_const _) i4, integral_const_mul,
        integral_indicator_one A.measurableSet]
      simp
    have := h φ lip
    rw [val μ cμ, val ν cν] at this
    simp only [Finset.sum_sub_distrib, mass]
    have e : g - g * μ.real A - (g - g * ν.real A) = -(g * (μ.real A - ν.real A)) := by ring
    rwa [e, abs_neg, abs_mul, abs_of_nonneg g0] at this
  obtain ⟨π, plan, cost⟩ := Transfer.sharp_plan dist_self dist_comm dist_triangle
    (fun _ _ => dist_nonneg) (Z.card - 1) Z (by have := ne.card_pos; omega) _ _ r
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    ((all μ cμ).trans (all ν cν).symm) bal
  refine (Transfer.wass_le cμ cν plan).trans (ENNReal.ofReal_le_ofReal (cost.trans ?_))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans hs) r0

end Design
end ChangingBlocks
