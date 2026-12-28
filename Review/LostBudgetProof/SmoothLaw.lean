module

public import Review.LostBudgetProof.Smooth

@[expose] public section

/-!
# Replaced trials: reports of two mixtures differ by at most √n times their distance
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- The replacement on types. -/
def smoothT (G : Subgroup (Equiv.Perm ι)) : Types G → Types G :=
  Quotient.map (sa := renamed G) (sb := renamed G) smooth (by
    rintro p q ⟨σ, hσ, h⟩
    exact ⟨σ, hσ, fun i => by simp only [smooth, h]⟩)

theorem smoothT_type (p : Simplex ι) : smoothT G (typeOf G p) = typeOf G (smooth p) := rfl

theorem smoothT_continuous : Continuous (smoothT G) := by
  refine Continuous.quotient_map' (s := renamed G) (t := renamed G) (f := smooth) ?_ _
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (((continuous_apply i).comp coe_continuous).div_const 2).add continuous_const

/-- Reports of two types after the replacement. -/
theorem smooth_reports (n : ℕ) (s t : Types G) :
    ∑ r : Quotient (reportSetoid G n), |chance G r.out (smoothT G s) - chance G r.out (smoothT G t)| ≤
      4 * (√n * (Fintype.card ι * typeDist G s t)) := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G s
  obtain ⟨q, rfl, e⟩ := typeDist_attained p t
  rw [e]
  refine le_trans ?_ (smooth_close p q n)
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x : Fin n → ι => Quotient.mk (reportSetoid G n) x)]
  refine Finset.sum_le_sum fun r _ => ?_
  have c (x : Fin n → ι) : Quotient.mk (reportSetoid G n) x = r ↔ alike G r.out x :=
    ⟨fun h => Quotient.exact (r.out_eq.trans h.symm), fun h => (Quotient.sound h).symm.trans r.out_eq⟩
  simp only [c]
  change |(∑ y : Fin n → ι with alike G r.out y, ∏ j, (smooth p).1 (y j)) -
    ∑ y : Fin n → ι with alike G r.out y, ∏ j, (smooth q).1 (y j)| ≤ _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Law of the reports of a mixture after the replacement. -/
def smoothLaw (μ : Measure (Types G)) (n : ℕ) (r : Quotient (reportSetoid G n)) : ℝ :=
  ∫ t, chance G r.out (smoothT G t) ∂μ

theorem smoothLaw_eq (μ : Measure (Types G)) (n : ℕ) (r : Quotient (reportSetoid G n)) :
    smoothLaw μ n r = law (μ.map (smoothT G)) n r := by
  obtain ⟨f, _, e⟩ := chance_shown G r.out
  have m : Measurable (smoothT G) := smoothT_continuous.measurable
  rw [smoothLaw, law]
  simp only [← e]
  rw [integral_map m.aemeasurable f.continuous.measurable.aestronglyMeasurable]

/-- After the replacement the discrepancy is at most a constant times √n times the distance. -/
theorem smooth_discrepancy {n : ℕ} (hn : 1 ≤ n) {μ ν : Measure (Types G)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : ENNReal.ofReal (discrepancy G n (smoothLaw μ n) (smoothLaw ν n)) ≤
      ENNReal.ofReal (4 * (√n * Fintype.card ι)) * wasserstein G μ ν := by
  have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have c0 : ENNReal.ofReal (4 * (√n * Fintype.card ι)) ≠ 0 := by
    have : Nonempty (Types G) := nonempty_of_isProbabilityMeasure μ
    obtain ⟨p, _⟩ := typeOf_surjective G (Classical.arbitrary _)
    have m0 := card_pos_of p
    have n0 : (0:ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  unfold wasserstein
  rw [ENNReal.mul_iInf_of_ne c0 ENNReal.ofReal_ne_top]
  refine le_iInf fun π => ?_
  rw [ENNReal.mul_iInf_of_ne c0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hπ => ?_
  have pπ : IsProbabilityMeasure π := ⟨by
    rw [← measure_univ (μ := μ), ← hπ.1, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl⟩
  choose f _ fe using fun r : Quotient (reportSetoid G n) => chance_shown G r.out
  let F (r : Quotient (reportSetoid G n)) : C(Types G, ℝ) := (f r).comp ⟨smoothT G, smoothT_continuous⟩
  have Fe (r t) : F r t = chance G r.out (smoothT G t) := fe r _
  have bd (r) : ∃ B, ∀ t, |F r t| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range (F r).continuous).isBounded.exists_norm_le
    exact ⟨B, fun t => hB _ ⟨t, rfl⟩⟩
  have i1 (r) : Integrable (fun z : Types G × Types G => F r z.1) π := by
    obtain ⟨B, hB⟩ := bd r
    exact .of_bound ((F r).continuous.measurable.comp measurable_fst).aestronglyMeasurable B
      (.of_forall fun z => hB _)
  have i2 (r) : Integrable (fun z : Types G × Types G => F r z.2) π := by
    obtain ⟨B, hB⟩ := bd r
    exact .of_bound ((F r).continuous.measurable.comp measurable_snd).aestronglyMeasurable B
      (.of_forall fun z => hB _)
  have e1 (r) : smoothLaw μ n r = ∫ z, F r z.1 ∂π := by
    simp only [smoothLaw, ← Fe]
    rw [← hπ.1, integral_map measurable_fst.aemeasurable (F r).continuous.measurable.aestronglyMeasurable]
  have e2 (r) : smoothLaw ν n r = ∫ z, F r z.2 ∂π := by
    simp only [smoothLaw, ← Fe]
    rw [← hπ.2, integral_map measurable_snd.aemeasurable (F r).continuous.measurable.aestronglyMeasurable]
  let H (z : Types G × Types G) : ℝ := ∑ r, |F r z.1 - F r z.2|
  have iH : Integrable H π := integrable_finsetSum _ fun r _ => ((i1 r).sub (i2 r)).abs
  have low : discrepancy G n (smoothLaw μ n) (smoothLaw ν n) ≤ ∫ z, H z ∂π := by
    have H0 : 0 ≤ ∫ z, H z ∂π := integral_nonneg fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ciSup_le fun j => ?_
    have p1 : (1/2:ℝ)^(j.val+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (mul_le_mul_of_nonneg_left (ciSup_le fun a => ?_) (by positivity)).trans
      (mul_le_of_le_one_left H0 p1)
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ r, |smoothLaw μ n r - smoothLaw ν n r| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [← sub_mul, abs_mul, abs_of_nonneg (above_mem r _ a).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (above_mem r _ a).2
      _ ≤ ∑ r, ∫ z, |F r z.1 - F r z.2| ∂π := Finset.sum_le_sum fun r _ => by
          rw [e1, e2, ← integral_sub (i1 r) (i2 r)]
          exact abs_integral_le_integral_abs
      _ = _ := (integral_finsetSum _ fun r _ => ((i1 r).sub (i2 r)).abs).symm
  refine (ENNReal.ofReal_le_ofReal low).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal iH (.of_forall fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := smooth_reports n z.1 z.2
  simp only [H, Fe]
  linarith

/-- The replacement halves distances. -/
theorem smoothT_dist (s t : Types G) : typeDist G (smoothT G s) (smoothT G t) = typeDist G s t / 2 := by
  have half (p q : Simplex ι) : dist (smooth p).1 (smooth q).1 = dist p.1 q.1 / 2 := by
    have e : (smooth p).1 - (smooth q).1 = (1/2:ℝ) • (p.1 - q.1) := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smooth_sub]; ring
    rw [dist_eq_norm, e, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by norm_num)]; ring
  obtain ⟨p, rfl⟩ := typeOf_surjective G s
  refine le_antisymm ?_ ?_
  · obtain ⟨q, rfl, e⟩ := typeDist_attained p t
    rw [e, ← half]
    exact typeDist_le _ _
  · obtain ⟨q, rfl⟩ := typeOf_surjective G t
    obtain ⟨q', h', e⟩ := typeDist_attained (smooth p) (typeOf G (smooth q))
    obtain ⟨σ, hσ, h⟩ := Quotient.exact h'.symm
    have eq : (smooth (q.rename σ)).1 = q'.1 := by
      funext i
      rw [← h i]; rfl
    rw [smoothT_type, smoothT_type, e, ← eq, half]
    have := typeDist_le (G := G) p (q.rename σ)
    rw [typeOf_rename hσ] at this
    linarith

end LostBudget
