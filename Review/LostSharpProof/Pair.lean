module

public import Review.LostSharpProof.Frame
public import Review.LostSharpProof.Moment
public import Review.LostStableProof.StableOne

@[expose] public section

/-!
# Two mixtures near a common centre with nearly the same reports
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostSharp
open LostTypes

variable {ι κ : Type*} [Fintype ι]

structure Frame (c : ι → κ) where
  p : ι → ℝ
  w : ℕ → ι → ℝ
  i₀ : ι
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  fixed : ∀ σ ∈ LostLabels.renamings c, ∀ i, p (σ i) = p i
  small : ∀ k i, |w k i| ≤ 1
  mean : ∀ k, ∑ i, p i * w k i = 0
  poly : ∀ (n : ℕ) (y : Fin n → ι), ∃ g : Polynomial ℝ, g.natDegree ≤ n/LostLabels.largest c ∧
    ∀ k, sums c y (w k) = g.eval (param k)
  far : ∀ j k, ∀ σ ∈ LostLabels.renamings c, ∃ s < LostLabels.largest c,
    apart (LostLabels.largest c) j k s ≤ |p i₀ * w j i₀ - p (σ i₀) * w k (σ i₀)|
  centred : (∀ k i, ∑ σ : LostLabels.renamings c, w k (σ.1 i) = 0) ∨ w 1 = 0

theorem frame_exists (c : ι → κ) (hι : 2 ≤ Fintype.card ι) : Nonempty (Frame c) := by
  obtain ⟨p, w, i₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ := frame c hι
  exact ⟨⟨p, w, i₀, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {c : ι → κ}

theorem factor_nonneg {ρ x : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (hx : |x| ≤ 1) : 0 ≤ 1 + ρ * x := by
  have := (abs_le.mp hx).1
  nlinarith

/-- The vector at relative distance ρ from the centre. -/
def Frame.vector (F : Frame c) (ρ : Set.Icc (0:ℝ) 1) (k : ℕ) : Simplex ι :=
  ⟨fun i => F.p i * (1 + ρ * F.w k i), fun i =>
    mul_nonneg (F.pos i) (factor_nonneg ρ.2.1 ρ.2.2 (F.small k i)), by
    have e (i : ι) : F.p i * (1 + ρ * F.w k i) = F.p i + ρ * (F.p i * F.w k i) := by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, F.total, F.mean]
    ring⟩

def Frame.type (F : Frame c) (ρ : Set.Icc (0:ℝ) 1) (k : ℕ) : Types (LostLabels.renamings c) :=
  typeOf _ (F.vector ρ k)

/-- Distance of the types. -/
theorem Frame.apart (F : Frame c) {δ : ℝ} {N : ℕ}
    (hδ : ∀ j < N, ∀ k < N, j ≠ k → ∀ s < LostLabels.largest c,
      δ ≤ LostSharp.apart (LostLabels.largest c) j k s)
    (ρ : Set.Icc (0:ℝ) 1) {j k : ℕ} (hj : j < N) (hk : k < N) (ne : j ≠ k) :
    ρ * δ ≤ typeDist _ (F.type ρ j) (F.type ρ k) := by
  obtain ⟨q, hq, e⟩ := typeDist_attained (F.vector ρ j) (F.type ρ k)
  rw [Frame.type, e]
  obtain ⟨σ, hσ, h⟩ := Quotient.exact hq.symm
  obtain ⟨s, hs, hd⟩ := F.far j k σ hσ
  refine le_trans ?_ (dist_le_pi_dist _ _ F.i₀)
  rw [← h, Real.dist_eq]
  change _ ≤ |F.p F.i₀ * (1 + ρ * F.w j F.i₀) - F.p (σ F.i₀) * (1 + ρ * F.w k (σ F.i₀))|
  have fx := F.fixed σ hσ F.i₀
  have e' : F.p F.i₀ * (1 + ρ * F.w j F.i₀) - F.p (σ F.i₀) * (1 + ρ * F.w k (σ F.i₀)) =
      ρ * (F.p F.i₀ * F.w j F.i₀ - F.p (σ F.i₀) * F.w k (σ F.i₀)) := by rw [fx]; ring
  rw [e', abs_mul, abs_of_nonneg ρ.2.1]
  exact mul_le_mul_of_nonneg_left ((hδ j hj k hk ne s hs).trans hd) ρ.2.1

/-- The averaged probabilities are the centre's times a sum of densities. -/
theorem Frame.average (F : Frame c) (ρ : Set.Icc (0:ℝ) 1) (k : ℕ) {n : ℕ} (x : Fin n → ι) :
    averageT (LostLabels.renamings c) x (F.type ρ k) =
      (∏ t, F.p (x t)) * ∑ σ : LostLabels.renamings c, ∏ t, (1 + ρ * F.w k (σ.1 (x t))) := by
  rw [Frame.type, averageT, onTypes_apply, LostTypes.average, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  change F.p (σ.1 (x t)) * _ = _
  rw [F.fixed σ.1 σ.2]

/-- Second moment of the difference, for weights that cancel polynomials. -/
theorem Frame.moment (F : Frame c) {N : ℕ} (s : ℕ → ℝ)
    (cancel : ∀ g : Polynomial ℝ, g.natDegree < N-1 → ∑ k ∈ range N, s k * g.eval (param k) = 0)
    (hb : 0 < LostLabels.largest c) (ρ : ℝ) {n : ℕ} (small : n * ρ^2 ≤ 1/4) :
    ∑ x : Fin n → ι, (∏ t, F.p (x t)) *
      (∑ k ∈ range N, s k * ∑ σ : LostLabels.renamings c, ∏ t, (1 + ρ * F.w k (σ.1 (x t))))^2 ≤
      4/3 * (Fintype.card (LostLabels.renamings c) * ∑ k ∈ range N, |s k|)^2 *
        (n * ρ^2)^(LostLabels.largest c * (N-1)) := by
  have e (g : ℕ → LostLabels.renamings c → ℝ) :
      ∑ z : Fin N × LostLabels.renamings c, s z.1 * g z.1 z.2 =
        ∑ k ∈ range N, s k * ∑ σ, g k σ := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun k => s k * ∑ σ, g k σ) N]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  have m := second_moment F.pos F.total (J := Fin N × LostLabels.renamings c) (fun z => s z.1)
    (f := fun z i => F.w z.1 (z.2.1 i)) (fun z i => F.small _ _) (fun z => by
      rw [← F.mean z.1, ← Equiv.sum_comp z.2.1 fun i => F.p i * F.w z.1 i]
      exact Finset.sum_congr rfl fun i _ => by rw [F.fixed z.2.1 z.2.2])
    (L := LostLabels.largest c * (N-1)) (fun j hj y => by
      rw [e fun k σ => ∏ t, F.w k (σ.1 (y t))]
      obtain ⟨g, dg, eg⟩ := F.poly j y
      have : g.natDegree < N-1 := dg.trans_lt ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm]))
      rw [← cancel g this]
      exact Finset.sum_congr rfl fun k _ => by rw [← eg]; rfl)
    small
  have e2 : ∑ z : Fin N × LostLabels.renamings c, |s z.1| =
      Fintype.card (LostLabels.renamings c) * ∑ k ∈ range N, |s k| := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun k => |s k|) N, Finset.mul_sum]
    simp
  rw [e2] at m
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) m
  rw [combo, e fun k σ => ∏ t, (1 + ρ * F.w k (σ.1 (x t)))]

/-! ## Finite mixtures -/

variable {G : Subgroup (Equiv.Perm ι)}

def mix {l : ℕ} (v : Fin l → ℝ) (t : Fin l → Types G) : Measure (Types G) :=
  ∑ i, ENNReal.ofReal (v i) • Measure.dirac (t i)

theorem mix_ae {l : ℕ} (v : Fin l → ℝ) (t : Fin l → Types G)
    {S : Set (Types G)} (hS : MeasurableSet S) (h : ∀ i, t i ∈ S) : ∀ᵐ r ∂mix v t, r ∈ S := by
  rw [ae_iff]
  change mix v t Sᶜ = 0
  simp only [mix, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ hS.compl]
  simp [h i]

theorem mix_probability {l : ℕ} {v : Fin l → ℝ} (t : Fin l → Types G) (hv : ∀ i, 0 < v i)
    (tv : ∑ i, v i = 1) : IsProbabilityMeasure (mix v t) := by
  refine ⟨?_⟩
  simp only [mix, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hv i).le), tv, ENNReal.ofReal_one]

theorem mix_integral [MeasurableSingletonClass (Types G)] {l : ℕ} {v : Fin l → ℝ}
    (t : Fin l → Types G) (hv : ∀ i, 0 < v i) (f : Types G → ℝ) :
    ∫ r, f r ∂mix v t = ∑ i, v i * f (t i) := by
  unfold mix
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hv i).le, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The mixture has exactly h types. -/
def types (h : ℕ) (μ : Measure (Types G)) : Prop :=
  ∃ s : Finset (Types G), s.card = h ∧ (∀ᵐ t ∂μ, t ∈ s) ∧ ∀ t ∈ s, μ {t} ≠ 0

theorem mix_types [MeasurableSingletonClass (Types G)] {l : ℕ} {v : Fin l → ℝ}
    {t : Fin l → Types G} (hv : ∀ i, 0 < v i) (inj : Function.Injective t) :
    types l (mix v t) := by
  refine ⟨univ.image t, by rw [Finset.card_image_of_injective _ inj]; simp,
    mix_ae v t (univ.image t).measurableSet (fun i => by simp), fun r hr => ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  simp only [mix, sum_apply, smul_apply, smul_eq_mul]
  intro h
  have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  rw [Measure.dirac_apply_of_mem (by simp), mul_one, ENNReal.ofReal_eq_zero] at this
  exact absurd (hv i) (not_lt.mpr this)

/-- Mixtures carried by sets at distance r are at distance r. -/
theorem wasserstein_ge {μ ν : Measure (Types G)} [IsProbabilityMeasure μ]
    {S T : Set (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) {r : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ T, r ≤ typeDist G x y) : ENNReal.ofReal r ≤ wasserstein G μ ν := by
  refine le_iInf₂ fun π hπ => ?_
  have pπ : π Set.univ = 1 := by
    rw [← measure_univ (μ := μ), ← hπ.1, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  have h1 : ∀ᵐ z ∂π, z.1 ∈ S := ae_of_ae_map measurable_fst.aemeasurable (by rwa [hπ.1])
  have h2 : ∀ᵐ z ∂π, z.2 ∈ T := ae_of_ae_map measurable_snd.aemeasurable (by rwa [hπ.2])
  calc ENNReal.ofReal r = ∫⁻ _, ENNReal.ofReal r ∂π := by rw [lintegral_const, pπ, mul_one]
    _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [h1, h2] with z k1 k2
        exact ENNReal.ofReal_le_ofReal (h _ k1 _ k2))

end LostSharp
