module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Two checks for the varying-law estimate in Paper 2. The first identifies
the factorial weights with moments on a probability space. The second
bounds a count by the ordinary pattern sum using the power mean inequality.
They do not claim a rank estimate. The caller supplies the draws and the
probabilistic upper bound on the unlisted systems.
-/

open MeasureTheory ProbabilityTheory Finset

namespace PatternMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Drawing a letter with its own weight and then dividing its weight by
the largest one yields the normalized block moment. The statement allows
zero masses. -/
theorem letter_moment [IsProbabilityMeasure μ] {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X : Ω → α} (hm : Measurable X)
    (w : α → ℝ) (law : ∀ i, (μ (X ⁻¹' {i})).toReal = w i) (p : ℝ) (j : ℕ) :
    (∫ ω, (w (X ω) / p) ^ j ∂μ) = (∑ i, w i ^ (j+1)) / p ^ j := by
  classical
  let A (i : α) := X ⁻¹' {i}
  have hA (i) : MeasurableSet (A i) := hm (measurableSet_singleton i)
  let f (i : α) := (A i).indicator (fun _ => (w i / p) ^ j)
  have hf (i) : Integrable (f i) μ := (integrable_const _).indicator (hA i)
  have hfun : (fun ω => (w (X ω) / p) ^ j) = fun ω => ∑ i, f i ω := by
    funext ω
    simp [f, A, Set.indicator]
  rw [hfun, integral_finsetSum _ (fun i _ => hf i), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [integral_indicator (hA i), setIntegral_const, smul_eq_mul, Measure.real,
    show (μ (A i)).toReal = w i from law i, div_pow, pow_succ, mul_div_assoc', mul_comm]

/-- For slots with individual moments S(j)^n/(j+1), the extra denominator
from the uniform multiplier turns each multinomial j! into (j+1)!. -/
theorem normalized_moment [IsProbabilityMeasure μ] {f : ℕ} (Y : Fin f → Ω → ℝ) (n r : ℕ) (S : ℕ → ℝ)
    (hind : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i ω, ‖Y i ω‖ ≤ 1)
    (hslot : ∀ i j, (∫ ω, Y i ω ^ j ∂μ) = S j ^ n / (j + 1 : ℝ)) :
    (∫ ω, (∑ i, Y i ω) ^ r ∂μ) / r.factorial =
      ∑ j ∈ piAntidiag (univ : Finset (Fin f)) r, ∏ i, S (j i) ^ n / (j i + 1).factorial := by
  have hint (j : Fin f → ℕ) : Integrable (fun ω ↦ ∏ i, Y i ω ^ j i) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hb i ω)
  simp_rw [sum_pow_eq_sum_piAntidiag]
  rw [integral_finsetSum _ (fun j _ ↦ (hint j).const_mul _), Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  rw [integral_const_mul, hind.integral_fun_prod_comp (f := fun i x ↦ x ^ j i)
    (fun i ↦ (hm i).aemeasurable) (by intro i; fun_prop)]
  simp_rw [hslot]
  have h := Nat.multinomial_spec univ j
  rw [(mem_piAntidiag.mp hj).1] at h
  rw [← h, Nat.cast_mul, Nat.cast_prod]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    prod_div_distrib, prod_mul_distrib]
  have hp : (Nat.multinomial univ j : ℝ) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos univ j).ne'
  field_simp

/-- Factor zero is uniform on the unit interval. Each of the remaining
n independent factors has j-th moment S(j). -/
theorem slot_moment {n : ℕ} (X : Fin (n + 1) → Ω → ℝ) (S : ℕ → ℝ) (j : ℕ)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hu : μ.map (X 0) = volume.restrict (Set.Ioc (0 : ℝ) 1))
    (hs : ∀ i : Fin n, (∫ ω, X i.succ ω ^ j ∂μ) = S j) :
    (∫ ω, (∏ i, X i ω) ^ j ∂μ) = S j ^ n / (j + 1 : ℝ) := by
  have hzero : (∫ ω, X 0 ω ^ j ∂μ) = 1 / (j + 1 : ℝ) := by
    rw [← integral_map (f := fun x : ℝ ↦ x ^ j) (hm 0).aemeasurable (by fun_prop), hu,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  simp_rw [← Finset.prod_pow]
  rw [hind.integral_fun_prod_comp (f := fun _ x ↦ x ^ j)
    (fun i ↦ (hm i).aemeasurable) (by intro i; fun_prop), Fin.prod_univ_succ, hzero]
  simp [hs, div_eq_mul_inv, mul_comm]

/-- Assemble the factorial identity from finite-law draws. Each slot
is the product of its independent factors. The products are independent
between slots.
The input supplies this joint law. -/
theorem identity_of_draws [IsProbabilityMeasure μ] {f n : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ) (p : ℝ) (l : ℕ)
    (A : Fin f → Fin n → Ω → α) (X : Fin f → Fin (n+1) → Ω → ℝ)
    (Y : Fin f → Ω → ℝ)
    (hm : ∀ i t, Measurable (A i t))
    (hlaw : ∀ i t a, (μ (A i t ⁻¹' {a})).toReal = w a)
    (hX : ∀ i, iIndepFun (X i) μ) (hxm : ∀ i t, Measurable (X i t))
    (hu : ∀ i, μ.map (X i 0) = volume.restrict (Set.Ioc (0 : ℝ) 1))
    (hletters : ∀ i t ω, X i (Fin.succ t) ω = w (A i t ω) / p)
    (hprod : ∀ i ω, Y i ω = ∏ t, X i t ω)
    (hY : iIndepFun Y μ) (hbound : ∀ i ω, ‖Y i ω‖ ≤ 1) :
    (∫ ω, (∑ i, Y i ω) ^ l ∂μ) / l.factorial =
      ∑ j ∈ piAntidiag (univ : Finset (Fin f)) l, ∏ i,
        ((∑ a, w a ^ (j i + 1)) / p ^ j i) ^ n / (j i + 1).factorial := by
  let S : ℕ → ℝ := fun j => (∑ a, w a ^ (j + 1)) / p ^ j
  refine normalized_moment Y n l S hY ?_ hbound ?_
  · intro i
    rw [show Y i = fun ω => ∏ t, X i t ω from funext (hprod i)]
    fun_prop
  · intro i j
    simp_rw [hprod]
    apply slot_moment (X i) S j (hX i) (hxm i) (hu i)
    intro t
    simp_rw [hletters]
    exact letter_moment (hm i t) w (hlaw i t) p j

variable [IsProbabilityMeasure μ] {r K : ℕ}

/-- The two sums share a probability space. Adding nonnegative slots gives
the pointwise order. No independence is needed for this step. -/
theorem moment_le {X Y : Ω → ℝ} (hK : 0 < K) (hr : r ≤ K)
    (hx : ∀ ω, 0 ≤ X ω) (hxy : ∀ ω, X ω ≤ Y ω)
    (hi : Integrable (fun ω => X ω ^ r) μ)
    (hj : Integrable (fun ω => Y ω ^ r) μ)
    (hk : Integrable (fun ω => Y ω ^ K) μ) :
    (∫ ω, X ω ^ r ∂μ) ≤ (∫ ω, Y ω ^ K ∂μ) ^ ((r : ℝ) / K) := by
  have hy (ω) := (hx ω).trans (hxy ω)
  have hp : 0 < (K : ℝ) := by exact_mod_cast hK
  have hq : 0 ≤ (r : ℝ) / K := by positivity
  have hq' : (r : ℝ) / K ≤ 1 := (div_le_one hp).2 (by exact_mod_cast hr)
  have he (ω) : (Y ω ^ K) ^ ((r : ℝ) / K) = Y ω ^ r := by
    rw [← Real.rpow_natCast_mul (hy ω), mul_div_cancel₀ _ hp.ne', Real.rpow_natCast]
  have hj' : Integrable (fun ω => (Y ω ^ K) ^ ((r : ℝ) / K)) μ := by
    simp_rw [he]
    exact hj
  refine (integral_mono hi hj (fun ω => pow_le_pow_left₀ (hx ω) (hxy ω) r)).trans ?_
  have h := (Real.concaveOn_rpow hq hq').le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun ω => pow_nonneg (hy ω) K)) hk hj'
  simpa only [he] using h

/-- Integer-power version, including the empty loss r = 0. -/
theorem moment_pow_le {X Y : Ω → ℝ} (hK : 0 < K) (hr : r ≤ K)
    (hx : ∀ ω, 0 ≤ X ω) (hxy : ∀ ω, X ω ≤ Y ω)
    (hi : Integrable (fun ω => X ω ^ r) μ)
    (hj : Integrable (fun ω => Y ω ^ r) μ)
    (hk : Integrable (fun ω => Y ω ^ K) μ) :
    (∫ ω, X ω ^ r ∂μ) ^ K ≤ (∫ ω, Y ω ^ K ∂μ) ^ r := by
  have h := pow_le_pow_left₀ (integral_nonneg (fun ω => pow_nonneg (hx ω) r))
    (moment_le hK hr hx hxy hi hj hk) K
  have hn : 0 ≤ ∫ ω, Y ω ^ K ∂μ :=
    integral_nonneg (fun ω => pow_nonneg ((hx ω).trans (hxy ω)) K)
  rwa [← Real.rpow_mul_natCast hn, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hK.ne'),
    Real.rpow_natCast] at h

/-- Absorb the moment into a denominator V with an allowed prefactor F.
The sharp max denominator takes F = 1 and V = max 1 (M / D^K). -/
theorem absorb {m M D V F : ℝ} (hK : 0 < K) (hr : r ≤ K)
    (hM : 0 ≤ M) (hD : 0 < D) (hV : 0 < V)
    (hmom : m ^ K ≤ M ^ r) (hden : max 1 (M / D ^ K) ≤ F * V) :
    m / V ≤ F * D ^ r := by
  have hone := (le_max_left _ _).trans hden
  have hbig := (div_le_iff₀ (pow_pos hD K)).mp ((le_max_right _ _).trans hden)
  apply (div_le_iff₀ hV).mpr
  rw [mul_right_comm]
  apply le_of_pow_le_pow_left₀ hK.ne' (mul_nonneg (zero_le_one.trans hone) (by positivity))
  calc
    _ ≤ M ^ r := hmom
    _ ≤ (F * V * D ^ K) ^ r := pow_le_pow_left₀ hM hbig _
    _ ≤ (F * V * D ^ r) ^ K := by
      rw [mul_pow, mul_pow (F * V) (D ^ r), ← pow_mul, ← pow_mul, Nat.mul_comm K r]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hone hr) (by positivity)

/-- W l is the sum of the first l slots, e.g. T i ω = U i ω * X i ω. -/
def W (T : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range l, T i ω

/-- U is the normalized upper count, V the normalized ordinary count.
A can include the polynomial, binomial and exponential factors. The ordinary
identity uses D^K = p^n. We retain the explicit factor f in the conclusion. -/
theorem aggregate {T : ℕ → Ω → ℝ} {L f : ℕ} {U V A D : ℝ}
    (hK : 0 < K) (hr : r ≤ K) (hL : L ≤ f) (hf : 1 ≤ f)
    (ht : ∀ i ω, 0 ≤ T i ω)
    (hi : Integrable (fun ω => W T L ω ^ r) μ)
    (hj : Integrable (fun ω => W T f ω ^ r) μ)
    (hk : Integrable (fun ω => W T f ω ^ K) μ)
    (hA : 0 ≤ A) (hD : 0 < D)
    (hu : U ≤ A * (∫ ω, W T L ω ^ r ∂μ)) (hv : 1 ≤ V)
    (he : V = ((K : ℝ) + 1) / f * ((∫ ω, W T f ω ^ K ∂μ) / D ^ K)) :
    U / V ≤ A * (f * D ^ r) := by
  have hn (l ω) : 0 ≤ W T l ω := Finset.sum_nonneg (fun i _ => ht i ω)
  have hle (ω) : W T L ω ≤ W T f ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL) (fun i _ _ => ht i ω)
  have hff : 1 ≤ (f : ℝ) := by exact_mod_cast hf
  have hp := zero_lt_one.trans_le hv
  have hm := moment_pow_le hK hr (hn L) hle hi hj hk
  have hM : 0 ≤ ∫ ω, W T f ω ^ K ∂μ :=
    integral_nonneg (fun ω => pow_nonneg (hn f ω) K)
  refine (div_le_div_of_nonneg_right hu hp.le).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  apply absorb hK hr hM hD hp hm
  refine max_le (one_le_mul_of_one_le_of_one_le hff hv) ?_
  rw [he, ← mul_assoc, mul_div_cancel₀ _ (zero_lt_one.trans_le hff).ne']
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))

end PatternMoments
