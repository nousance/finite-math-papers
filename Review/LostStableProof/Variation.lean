module

public import Review.LostTypesProof.Reports

@[expose] public section

/-!
# Total variation of reports bounds the integrals of invariant polynomials
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostTypes

variable {ι : Type*} [Fintype ι]

/-- Results of the trials with the same report. -/
def reportSetoid (G : Subgroup (Equiv.Perm ι)) (n : ℕ) : Setoid (Fin n → ι) where
  r := alike G
  iseqv :=
    { refl := alike_refl G
      symm := fun ⟨σ, hσ, h⟩ => ⟨σ⁻¹, G.inv_mem hσ, fun i => by rw [← h]; simp⟩
      trans := fun ⟨σ, hσ, h⟩ ⟨τ, hτ, k⟩ =>
        ⟨σ * τ, G.mul_mem hσ hτ, fun i => by rw [Equiv.Perm.mul_apply, h, k]⟩ }

/-- Total variation distance of the report laws. -/
def variation (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (μ ν : Measure (Types G)) : ℝ :=
  (1/2) * ∑ r : Quotient (reportSetoid G n), |∫ t, chance G r.out t ∂μ - ∫ t, chance G r.out t ∂ν|

variable {G : Subgroup (Equiv.Perm ι)}

theorem chance_alike {n : ℕ} {x y : Fin n → ι} (h : alike G x y) (t : Types G) :
    chance G x t = chance G y t := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  have s : ∀ z, alike G x z ↔ alike G y z := fun z =>
    ⟨fun k => (reportSetoid G n).iseqv.trans ((reportSetoid G n).iseqv.symm h) k,
      fun k => (reportSetoid G n).iseqv.trans h k⟩
  change ∑ z : Fin n → ι with alike G x z, _ = ∑ z : Fin n → ι with alike G y z, _
  simp only [s]

/-- The difference of the integrals of an averaged product. -/
def gapOf (μ ν : Measure (Types G)) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∫ t, averageT G x t ∂μ - ∫ t, averageT G x t ∂ν

theorem sum_gap (μ ν : Measure (Types G)) (n : ℕ) :
    ∑ x : Fin n → ι, |gapOf μ ν x| = 2 * Fintype.card G * variation G n μ ν := by
  have cg : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have e (x : Fin n → ι) : |gapOf μ ν x| = Fintype.card G *
      (|∫ t, chance G x t ∂μ - ∫ t, chance G x t ∂ν| / size G x) := by
    have sp : (0:ℝ) < size G x := by exact_mod_cast size_pos G x
    simp only [gapOf, averageT_eq, integral_const_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos cg sp)]
    ring
  simp only [e]
  rw [← Finset.mul_sum, ← Finset.sum_fiberwise (s := univ) (g := fun x => (Quotient.mk (reportSetoid G n) x))]
  have f (r : Quotient (reportSetoid G n)) :
      ∑ x : Fin n → ι with Quotient.mk (reportSetoid G n) x = r,
        |∫ t, chance G x t ∂μ - ∫ t, chance G x t ∂ν| / size G x =
      |∫ t, chance G r.out t ∂μ - ∫ t, chance G r.out t ∂ν| := by
    have al {x : Fin n → ι} (h : Quotient.mk (reportSetoid G n) x = r) : alike G r.out x :=
      Quotient.exact (r.out_eq.trans h.symm)
    have sz {x : Fin n → ι} (h : alike G r.out x) : size G x = size G r.out := by
      unfold size
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun k => (reportSetoid G n).iseqv.trans h k,
        fun k => (reportSetoid G n).iseqv.trans ((reportSetoid G n).iseqv.symm h) k⟩
    have c : (univ.filter fun x : Fin n → ι => Quotient.mk (reportSetoid G n) x = r) =
        univ.filter fun x => alike G r.out x := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨al, fun h => (Quotient.sound h).symm.trans r.out_eq⟩
    rw [Finset.sum_congr rfl fun x hx => by
      have h := al (Finset.mem_filter.mp hx).2
      rw [sz h, show (fun t => chance G x t) = fun t => chance G r.out t from
        funext fun t => (chance_alike h t).symm]]
    rw [Finset.sum_const, c]
    change size G r.out • _ = _
    have sp : (0:ℝ) < size G r.out := by exact_mod_cast size_pos G r.out
    rw [nsmul_eq_mul]
    field_simp
  simp only [f, variation]
  ring

theorem sum_gap_succ (μ ν : Measure (Types G)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) : ∑ x : Fin n → ι, |gapOf μ ν x| ≤ ∑ x : Fin (n+1) → ι, |gapOf μ ν x| := by
  have e (y : Fin n → ι) : gapOf μ ν y = ∑ i, gapOf μ ν (Fin.snoc y i : Fin (n+1) → ι) := by
    have e (ρ : Measure (Types G)) [IsProbabilityMeasure ρ] : ∫ t, averageT G y t ∂ρ =
        ∑ i, ∫ t, averageT G (Fin.snoc y i : Fin (n+1) → ι) t ∂ρ := by
      rw [← integral_finsetSum _ (fun i _ => LostPrinciple.integrable _ ρ)]
      exact integral_congr_ae (.of_forall fun p => average_snoc G y p)
    simp only [gapOf, e μ, e ν, Finset.sum_sub_distrib]
  calc _ ≤ ∑ y : Fin n → ι, ∑ i, |gapOf μ ν (Fin.snoc y i : Fin (n+1) → ι)| :=
        Finset.sum_le_sum fun y _ => by rw [e]; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : ι × (Fin n → ι), |gapOf μ ν (Fin.snoc z.2 z.1 : Fin (n+1) → ι)| := by
        rw [Fintype.sum_prod_type_right]
    _ = _ := (Fin.snocEquiv fun _ => ι).sum_comp fun x : Fin (n+1) → ι => |gapOf μ ν x|

/-- Fewer trials show less. -/
theorem gap_le (μ ν : Measure (Types G)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m n : ℕ} (h : m ≤ n) (y : Fin m → ι) :
    |gapOf μ ν y| ≤ 2 * Fintype.card G * variation G n μ ν := by
  have mono : Monotone fun n => ∑ x : Fin n → ι, |gapOf μ ν x| :=
    monotone_nat_of_le_succ fun n => sum_gap_succ μ ν n
  rw [← sum_gap]
  exact (Finset.single_le_sum (f := fun x => |gapOf μ ν x|) (fun x _ => abs_nonneg _)
    (Finset.mem_univ y)).trans (mono h)

/-- The difference of integrals as a linear functional. -/
def difference (μ ν : Measure (Types G)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    C(Types G, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ t, f t ∂μ - ∫ t, f t ∂ν
  map_add' f g := by
    simp only [add_apply]
    rw [integral_add (LostPrinciple.integrable _ μ) (LostPrinciple.integrable _ μ),
      integral_add (LostPrinciple.integrable _ ν) (LostPrinciple.integrable _ ν)]
    ring
  map_smul' c f := by
    simp only [smul_apply, smul_eq_mul, integral_const_mul, RingHom.id_apply]
    ring

/-- The difference of the integrals of one invariant polynomial is at most a constant times the
total variation. The constant depends on the polynomial only. -/
theorem shown_bound (G : Subgroup (Equiv.Perm ι)) {k : ℕ} {f : C(Types G, ℝ)} (hf : f ∈ shown G k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (μ ν : Measure (Types G)) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν), k ≤ n → |difference μ ν f| ≤ C * variation G n μ ν := by
  replace hf := shown_average G hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, hm, y, rfl⟩ := hf
    exact ⟨2 * Fintype.card G, by positivity, fun n μ ν _ _ h => gap_le μ ν (hm.trans h) y⟩
  | zero => exact ⟨0, le_rfl, fun n μ ν _ _ h => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨C, C0, hC⟩ := hf
    obtain ⟨D, D0, hD⟩ := hg
    refine ⟨C + D, add_nonneg C0 D0, fun n μ ν pμ pν h => ?_⟩
    rw [map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC n μ ν pμ pν h) (hD n μ ν pμ pν h))
  | smul c f _ hf =>
    obtain ⟨C, C0, hC⟩ := hf
    refine ⟨|c| * C, mul_nonneg (abs_nonneg _) C0, fun n μ ν pμ pν h => ?_⟩
    rw [map_smul, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC n μ ν pμ pν h) (abs_nonneg _)

end LostTypes
