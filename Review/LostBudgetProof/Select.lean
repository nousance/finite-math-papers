module

public import Review.LostBudgetProof.Kernel
public import Review.LostBudgetProof.Point

@[expose] public section

/-!
# From discrepancies at the levels of the distances to mass across every gap
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι κ : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- Two points of P have a distance of the order of level l. -/
def Selected (P : Finset (Types G)) (J l : ℕ) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, acc J l ≤ typeDist G x y ∧ typeDist G x y < 2 * acc J l

theorem level_of {J : ℕ} {d : ℝ} (d0 : 1/2^J ≤ d) (d1 : d ≤ 1) :
    ∃ l ≤ J, acc J l ≤ d ∧ d < 2 * acc J l := by
  have p : (0:ℝ) < 2^J := by positivity
  have ex : ∃ l, d < 2 * acc J l := ⟨J, by rw [acc, div_self p.ne']; linarith⟩
  refine ⟨Nat.find ex, Nat.find_min' ex (by rw [acc, div_self p.ne']; linarith), ?_, Nat.find_spec ex⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
  · rw [z, acc, pow_zero]; exact d0
  · have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    rw [not_lt] at this
    refine le_trans (le_of_eq ?_) this
    obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j+1 := ⟨Nat.find ex - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel, acc, acc, pow_succ]; ring

theorem root_len {L J l : ℕ} (hL : 1 ≤ L) (hl : l ≤ J) : 1 ≤ √((L*4^(J-l) : ℕ):ℝ) * acc J l := by
  have a := acc_size hl
  have r0 : (0:ℝ) < √((4^(J-l) : ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [← a, mul_one_div, one_le_div r0]
  refine Real.sqrt_le_sqrt ?_
  exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)

theorem root_len_eq {L J l : ℕ} (hl : l ≤ J) : √((L*4^(J-l) : ℕ):ℝ) * acc J l = √L := by
  have r0 : (0:ℝ) < √((4^(J-l) : ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [← acc_size hl, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp

theorem smoothT_injective : Function.Injective (smoothT G) := fun s t h => by
  have := smoothT_dist s t
  rw [h, typeDist_self] at this
  exact typeDist_eq_zero (by linarith)

theorem map_real [MeasurableSingletonClass (Types G)] (ν : Measure (Types G)) (a : Types G) :
    (ν.map (smoothT G)).real {smoothT G a} = ν.real {a} := by
  rw [Measure.real, Measure.map_apply smoothT_continuous.measurable (measurableSet_singleton _)]
  congr 2
  ext x
  simp [smoothT_injective.eq_iff]

/-- Mass across a gap in the support, from the level of the gap. -/
theorem mass_close (c : ι → κ) (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ) (P Q A : Finset (Types (LostLabels.renamings c)))
      (ν μ : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure ν)
      (_ : IsProbabilityMeasure μ), Q ⊆ P → Q.card ≤ 2*h → (∀ᵐ x ∂ν, x ∈ Q) → (∀ᵐ x ∂μ, x ∈ Q) →
      A ⊆ Q → ∀ M : ℝ, 0 ≤ M →
      (∀ l ≤ J, Selected P J l → acc J l *
        discrepancy _ (LostLabels.largest c * (2*h-1) * 4^(J-l))
          (smoothLaw ν (LostLabels.largest c * (2*h-1) * 4^(J-l)))
          (smoothLaw μ (LostLabels.largest c * (2*h-1) * 4^(J-l))) ≤ M) →
      ∀ s : ℝ, 0 ≤ s → (∀ a ∈ A, ∀ x ∈ Q \ A, s ≤ typeDist _ a x) →
        s * |∑ a ∈ A, (ν.real {a} - μ.real {a})| ≤ 1/2^J + C * M := by
  obtain ⟨C, C0, hC⟩ := cut_mass c hb hh
  set L := LostLabels.largest c * (2*h-1) with hL
  have L1 : 1 ≤ L := Nat.mul_pos hb (by omega)
  refine ⟨2 * (C * 2^L), by positivity, fun J P Q A ν μ pν pμ QP cQ hν hμ AQ M M0 lev s s0 cross => ?_⟩
  have sing := singletons (block_separates (c := c) hb)
  have tot {ρ : Measure (Types (LostLabels.renamings c))} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Q) :
      ∑ x ∈ Q, ρ.real {x} = 1 := by
    have := LostPrinciple.integral_atoms hρ 1
    simpa using this.symm
  have ε0 : (0:ℝ) < 1/2^J := by positivity
  have R0 : 0 ≤ 1/2^J + 2 * (C * 2^L) * M := by positivity
  have w1 : |∑ a ∈ A, (ν.real {a} - μ.real {a})| ≤ 1 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg AQ fun x _ _ => (measureReal_nonneg : 0 ≤ ν.real {x})
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg AQ fun x _ _ => (measureReal_nonneg : 0 ≤ μ.real {x})
    have h3 := Finset.sum_nonneg fun x (_ : x ∈ A) => (measureReal_nonneg : 0 ≤ ν.real {x})
    have h4 := Finset.sum_nonneg fun x (_ : x ∈ A) => (measureReal_nonneg : 0 ≤ μ.real {x})
    rw [tot hν] at h1
    rw [tot hμ] at h2
    rw [Finset.sum_sub_distrib, abs_le]
    constructor <;> linarith
  rcases A.eq_empty_or_nonempty with rfl | Ane
  · simpa using R0
  rcases (Q \ A).eq_empty_or_nonempty with e | Bne
  · have : A = Q := le_antisymm AQ (Finset.sdiff_eq_empty_iff_subset.mp e)
    rw [this, Finset.sum_sub_distrib, tot hν, tot hμ]
    simpa using R0
  -- the closest pair across the gap
  obtain ⟨⟨a, x⟩, hax, least⟩ := Finset.exists_min_image (A ×ˢ (Q \ A)) (fun z => typeDist _ z.1 z.2)
    (Ane.product Bne)
  obtain ⟨ha, hx⟩ := Finset.mem_product.mp hax
  simp only at ha hx least
  set d := typeDist (LostLabels.renamings c) a x with hd
  have sd : s ≤ d := cross a ha x hx
  have least' (a' x') (h1 : a' ∈ A) (h2 : x' ∈ Q \ A) : d ≤ typeDist _ a' x' :=
    least (a', x') (Finset.mem_product.mpr ⟨h1, h2⟩)
  rcases lt_or_ge d (1/2^J) with small | big
  · calc _ ≤ 1/2^J * 1 := mul_le_mul (sd.trans small.le) w1 (abs_nonneg _) ε0.le
      _ ≤ _ := by
        have : 0 ≤ 2 * (C * 2^L) * M := by positivity
        linarith
  obtain ⟨l, lJ, l1, l2⟩ := level_of big (typeDist_le_one a x)
  have Sel : Selected P J l := ⟨a, QP (AQ ha), x, QP (Finset.mem_sdiff.mp hx).1, l1, l2⟩
  have b := lev l lJ Sel
  set n := L * 4^(J-l) with hn
  have Ln : L ≤ n := Nat.le_mul_of_pos_right _ (by positivity)
  have mf : Measurable (smoothT (LostLabels.renamings c)) := smoothT_continuous.measurable
  have p1 : IsProbabilityMeasure (ν.map (smoothT _)) := ⟨by
    rw [Measure.map_apply mf MeasurableSet.univ]; simp⟩
  have p2 : IsProbabilityMeasure (μ.map (smoothT _)) := ⟨by
    rw [Measure.map_apply mf MeasurableSet.univ]; simp⟩
  have mem {ρ : Measure (Types (LostLabels.renamings c))} (hρ : ∀ᵐ x ∂ρ, x ∈ Q) :
      ∀ᵐ x ∂ρ.map (smoothT _), x ∈ Q.image (smoothT _) := by
    refine (ae_map_iff mf.aemeasurable (Finset.measurableSet (Q.image (smoothT _)))).mpr ?_
    filter_upwards [hρ] with x hx
    exact Finset.mem_image_of_mem _ hx
  have r := hC n Ln (ν.map (smoothT _)) (μ.map (smoothT _)) p1 p2 (Q.image (smoothT _)) (A.image (smoothT _))
    (Finset.card_image_le.trans cQ) (mem hν) (mem hμ) (Finset.image_subset_image AQ) (1/2) (by norm_num)
    (by norm_num) (by
      intro a' ha' x' hx'
      obtain ⟨a₁, h1, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hx'
      obtain ⟨x₁, h2, rfl⟩ := Finset.mem_image.mp h3
      have h5 : x₁ ∉ A := fun k => h4 (Finset.mem_image_of_mem _ k)
      have h6 := least' a₁ x₁ h1 (Finset.mem_sdiff.mpr ⟨h2, h5⟩)
      refine le_min (by norm_num) ?_
      rw [smoothT_dist]
      have h7 := root_len L1 lJ
      have h8 := mul_le_mul_of_nonneg_left (l1.trans h6) (Real.sqrt_nonneg ((L * 4^(J-l) : ℕ):ℝ))
      rw [← hn] at h7 h8
      linarith)
  rw [Finset.sum_image fun x _ y _ h => smoothT_injective h] at r
  simp only [map_real] at r
  rw [show law (ν.map (smoothT _)) n = smoothLaw ν n from funext fun r => (smoothLaw_eq _ _ _).symm,
    show law (μ.map (smoothT _)) n = smoothLaw μ n from funext fun r => (smoothLaw_eq _ _ _).symm] at r
  set D := discrepancy _ n (smoothLaw ν n) (smoothLaw μ n) with hD
  have D0 : 0 ≤ D := disc_nonneg _ _ _
  have e : C * D / (1/2)^L = C * 2^L * D := by
    rw [div_pow, one_pow]; field_simp
  rw [e] at r
  calc _ ≤ (2 * acc J l) * (C * 2^L * D) :=
        mul_le_mul (sd.trans l2.le) r (abs_nonneg _) (by have := acc_pos J l; positivity)
    _ = 2 * (C * 2^L) * (acc J l * D) := by ring
    _ ≤ 2 * (C * 2^L) * M := mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _ := by linarith

end LostBudget
