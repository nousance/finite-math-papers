module

public import Review.LostTypesProof.Basic

@[expose] public section

/-!
# Reports of size n show the invariant polynomials of degree at most n
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostTypes

variable {ι : Type*} [Fintype ι]

/-- The probability of one result of the trials, added up over all renamings. -/
def average (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (y : Fin n → ι) (p : ι → ℝ) : ℝ :=
  ∑ σ : G, ∏ j, p (σ.1 (y j))

theorem average_continuous (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (y : Fin n → ι) :
    Continuous (average G y) := by
  unfold average
  fun_prop

theorem average_alike {G : Subgroup (Equiv.Perm ι)} {n : ℕ} {x y : Fin n → ι} (h : alike G x y)
    (p : ι → ℝ) : average G x p = average G y p := by
  obtain ⟨σ, hc, hn⟩ := h
  unfold average
  rw [← Equiv.sum_comp (Equiv.mulRight (⟨σ, hc⟩ : G)⁻¹)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [prod_count x (fun i => p (((Equiv.mulRight (⟨σ, hc⟩ : G)⁻¹) τ).1 i)),
    prod_count y (fun i => p (τ.1 i)), ← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hn]
  simp

theorem average_renamed (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (y : Fin n → ι) (σ : Equiv.Perm ι)
    (hσ : σ ∈ G) (p : ι → ℝ) : average G y (fun i => p (σ i)) = average G y p := by
  unfold average
  exact Equiv.sum_comp (Equiv.mulLeft (⟨σ, hσ⟩ : G)) (fun τ : G => ∏ j, p (τ.1 (y j)))

def averageT (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (y : Fin n → ι) : C(Types G, ℝ) :=
  onTypes G (average G y) (average_continuous G y) (average_renamed G y)

/-- The number of results with the same report. -/
def size (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) : ℕ :=
  (univ.filter fun y : Fin n → ι => alike G x y).card

theorem size_pos (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) : 0 < size G x :=
  Finset.card_pos.mpr ⟨x, by simp [alike_refl]⟩

theorem size_mul_average (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) (p : Simplex ι) :
    (size G x : ℝ) * average G x p.1 = Fintype.card G * chance G x (typeOf G p) := by
  have h1 : ∑ y : Fin n → ι with alike G x y, average G y p.1 = size G x * average G x p.1 := by
    rw [Finset.sum_congr rfl (g := fun _ => average G x p.1)
      (fun y hy => (average_alike (Finset.mem_filter.mp hy).2 p.1).symm)]
    simp [size]
  rw [← h1]
  unfold average
  rw [Finset.sum_comm]
  have h2 (σ : G) : ∑ y : Fin n → ι with alike G x y, ∏ j, p.1 (σ.1 (y j)) =
      chance G x (typeOf G p) := sum_alike G x σ.2 fun y => ∏ j, p.1 (y j)
  simp [h2]

theorem chance_eq (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) (t : Types G) :
    chance G x t = size G x / Fintype.card G * averageT G x t := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  have h : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [averageT, onTypes_apply, div_mul_eq_mul_div, size_mul_average, mul_div_cancel_left₀ _ h]

theorem averageT_eq (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) (t : Types G) :
    averageT G x t = Fintype.card G / size G x * chance G x t := by
  have h : (size G x : ℝ) ≠ 0 := by exact_mod_cast (size_pos G x).ne'
  have h' : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [chance_eq]
  field_simp

/-- On probability vectors one more trial can be added and summed out. -/
theorem average_snoc (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (y : Fin n → ι) (t : Types G) :
    averageT G y t = ∑ i, averageT G (Fin.snoc y i : Fin (n+1) → ι) t := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  simp only [averageT, onTypes_apply]
  unfold average
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.mul_sum, Equiv.sum_comp σ.1 p.1, p.2.2, mul_one]

/-- Equal report laws for size n give equal averages for every size up to n. -/
theorem averages {G : Subgroup (Equiv.Perm ι)} {μ ν : Measure (Types G)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (h : ∀ x : Fin n → ι, ∫ t, chance G x t ∂μ = ∫ t, chance G x t ∂ν) {m : ℕ}
    (hm : m ≤ n) : ∀ y : Fin m → ι, ∫ t, averageT G y t ∂μ = ∫ t, averageT G y t ∂ν := by
  induction hm using Nat.decreasingInduction with
  | self =>
    intro y
    simp only [averageT_eq, integral_const_mul]
    exact congrArg _ (h y)
  | of_succ k _ ih =>
    intro y
    have e (ρ : Measure (Types G)) [IsProbabilityMeasure ρ] : ∫ t, averageT G y t ∂ρ =
        ∑ i, ∫ t, averageT G (Fin.snoc y i : Fin (k+1) → ι) t ∂ρ := by
      rw [← integral_finsetSum _ (fun i _ => LostPrinciple.integrable _ ρ)]
      exact integral_congr_ae (.of_forall fun p => average_snoc G y p)
    rw [e μ, e ν]
    exact Finset.sum_congr rfl fun i _ => ih _

/-- Every monomial comes from some result of the trials. -/
theorem monomial_trials (m : ι → ℕ) :
    ∃ y : Fin (∑ i, m i) → ι, ∀ p : ι → ℝ, ∏ j, p (y j) = ∏ i, p i ^ m i := by
  have e : Fin (∑ i, m i) ≃ Σ i, Fin (m i) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun j => (e j).1, fun p => ?_⟩
  rw [Equiv.prod_comp e (fun s => p s.1), Fintype.prod_sigma]
  simp

/-- The averages of up to n trials span what is shown. -/
theorem shown_average (G : Subgroup (Equiv.Perm ι)) {n : ℕ} {f : C(Types G, ℝ)}
    (hf : f ∈ shown G n) :
    f ∈ Submodule.span ℝ {g | ∃ m ≤ n, ∃ y : Fin m → ι, g = averageT G y} := by
  obtain ⟨P, dP, iP, eP⟩ := hf
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : f = (Fintype.card G : ℝ)⁻¹ • ∑ m ∈ P.support,
      P.coeff m • averageT G (Classical.choose (monomial_trials (m : ι → ℕ))) := by
    ext t
    obtain ⟨p, rfl⟩ := typeOf_surjective G t
    have h1 : ∑ σ : G, MvPolynomial.eval (fun i => p.1 (σ.1 i)) P =
        Fintype.card G * MvPolynomial.eval p.1 P := by
      rw [Finset.sum_congr rfl (g := fun _ => MvPolynomial.eval p.1 P) (fun σ _ => ?_)]
      · simp
      · conv_rhs => rw [← iP σ.1 σ.2, MvPolynomial.eval_rename]
        rfl
    rw [eP, smul_apply, sum_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hG,
      ← h1]
    simp only [MvPolynomial.eval_eq', smul_apply, averageT, onTypes_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, average]
    congr 1
    exact Finset.sum_congr rfl fun σ _ =>
      (Classical.choose_spec (monomial_trials (m : ι → ℕ)) (fun i => p.1 (σ.1 i))).symm
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_)
  refine Submodule.subset_span ⟨_, ?_, _, rfl⟩
  have := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  exact this.trans dP

theorem chance_shown (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) :
    ∃ f ∈ shown G n, ∀ t, f t = chance G x t := by
  let P : MvPolynomial ι ℝ := ∑ y : Fin n → ι with alike G x y, ∏ j, MvPolynomial.X (y j)
  have inv : ∀ σ ∈ G, MvPolynomial.rename σ P = P := fun σ hσ => by
    simp only [P, map_sum, map_prod, MvPolynomial.rename_X]
    exact sum_alike G x hσ fun y => ∏ j, (MvPolynomial.X (y j) : MvPolynomial ι ℝ)
  have deg : P.totalDegree ≤ n := by
    refine MvPolynomial.totalDegree_finsetSum_le fun y _ => ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp
  obtain ⟨f, hf, e⟩ := poly_shown G P inv
  refine ⟨f, (shown_report G).mono deg hf, fun t => ?_⟩
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  rw [e]
  simp [P, chance, typeOf]

theorem reports_iff (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (μ ν : Measure (Types G))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ x : Fin n → ι, ∫ t, chance G x t ∂μ = ∫ t, chance G x t ∂ν) ↔
      LostPrinciple.agree (shown G) n μ ν := by
  constructor
  · intro h f hf
    replace hf := shown_average G hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨m, hm, y, rfl⟩ := hf
      exact averages h hm y
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [add_apply]
      rw [integral_add (LostPrinciple.integrable _ μ) (LostPrinciple.integrable _ μ),
        integral_add (LostPrinciple.integrable _ ν) (LostPrinciple.integrable _ ν), hf, hg]
    | smul c f _ hf =>
      simp only [smul_apply, smul_eq_mul, integral_const_mul, hf]
  · intro h x
    obtain ⟨f, hf, e⟩ := chance_shown G x
    simpa only [e] using h f hf

end LostTypes
