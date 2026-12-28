module

public import Review.LostTypicalProof.Curve

@[expose] public section

/-!
# Three slots: four types on a curve with one pole
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

/-- Two steps: a nonnegative member first confines the law, and on its zero set a second
member is nonnegative. -/
theorem identified_on {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] [MeasurableSingletonClass K] {ι : Type*} [Fintype ι]
    {A : Submodule ℝ C(K, ℝ)} (x : ι → K) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (tw : ∑ i, w i = 1) {G F : C(K, ℝ)} (hG : G ∈ A) (hF : F ∈ A) (posG : ∀ t, 0 ≤ G t)
    (pos : ∀ t, G t = 0 → 0 ≤ F t) (zero : ∀ t, (G t = 0 ∧ F t = 0) ↔ ∃ i, t = x i)
    (sep : ∀ i, ∃ g ∈ A, g (x i) = 1 ∧ ∀ j, x j ≠ x i → g (x j) = 0)
    {ν : Measure K} [IsProbabilityMeasure ν] (h : ∀ f ∈ A, ∫ t, f t ∂ν = ∫ t, f t ∂mix x w) :
    ν = mix x w := by
  have := mix_law x hw tw
  have zG : ∫ t, G t ∂ν = 0 := by
    rw [h G hG, mix_integral x hw]
    exact Finset.sum_eq_zero fun i _ => by rw [((zero _).mpr ⟨i, rfl⟩).1, mul_zero]
  have zF : ∫ t, F t ∂ν = 0 := by
    rw [h F hF, mix_integral x hw]
    exact Finset.sum_eq_zero fun i _ => by rw [((zero _).mpr ⟨i, rfl⟩).2, mul_zero]
  have cG := (integral_eq_zero_iff_of_nonneg (fun t => posG t) (LostPrinciple.integrable G ν)).mp zG
  have cF := (integral_eq_zero_iff_of_nonneg_ae (cG.mono fun t ht => pos t ht)
    (LostPrinciple.integrable F ν)).mp zF
  have cν : ∀ᵐ t ∂ν, t ∈ univ.image x := by
    filter_upwards [cG, cF] with t h1 h2
    obtain ⟨i, rfl⟩ := (zero t).mp ⟨h1, h2⟩
    simp
  have cμ : ∀ᵐ t ∂mix x w, t ∈ univ.image x := by
    rw [ae_iff]
    simp only [mix, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp
  refine LostPrinciple.eq_of_atoms cν cμ fun t ht => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨g, hg, g1, g0⟩ := sep i
  have k (ρ : Measure K) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ univ.image x) :
      ∫ t, g t ∂ρ = ρ.real {x i} := by
    rw [LostPrinciple.integral_atoms hρ, Finset.sum_eq_single_of_mem _ ht, g1, mul_one]
    intro t ht' ne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht'
    rw [g0 j ne, mul_zero]
  rw [← k ν cν, ← k _ cμ, h g hg]

theorem upper_on {r h n : ℕ} (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ} (hw : ∀ i, 0 < w i)
    (tw : ∑ i, w i = 1) {G F : (Fin r → ℝ) → ℝ} (hG : G ∈ low r n) (hF : F ∈ low r n)
    (posG : ∀ q : Simplex (Fin (r+1)), 0 ≤ G (place q.1))
    (pos : ∀ q : Simplex (Fin (r+1)), G (place q.1) = 0 → 0 ≤ F (place q.1))
    (zero : ∀ q : Simplex (Fin (r+1)), (G (place q.1) = 0 ∧ F (place q.1) = 0) ↔
      ∃ i, place q.1 = place (p i).1)
    (sep : ∀ i, ∃ g ∈ low r n, g (place (p i).1) = 1 ∧
      ∀ j, place (p j).1 ≠ place (p i).1 → g (place (p j).1) = 0) :
    identifies ⊤ n (blend ⊤ p w) := by
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  refine identifies_iff.mpr fun ν hν k => ?_
  obtain ⟨f, hf, ef⟩ := low_shown hF
  obtain ⟨f', hf', ef'⟩ := low_shown hG
  refine identified_on (fun i => typeOf ⊤ (p i)) hw tw hf' hf (fun t => ?_) (fun t => ?_)
    (fun t => ?_) (fun i => ?_) k
  · obtain ⟨q, rfl⟩ := typeOf_surjective _ t
    rw [ef']; exact posG q
  · obtain ⟨q, rfl⟩ := typeOf_surjective _ t
    rw [ef', ef]; exact pos q
  · obtain ⟨q, rfl⟩ := typeOf_surjective _ t
    rw [ef, ef', zero]
    exact exists_congr fun i => ⟨place_inj, place_type⟩
  · obtain ⟨g, hg, g1, g0⟩ := sep i
    obtain ⟨g', hg', eg⟩ := low_shown hg
    refine ⟨g', hg', by rw [eg, g1], fun j hj => ?_⟩
    rw [eg]
    exact g0 j fun k => hj (place_inj k)

/-- The curve (x - x₀) z = ρ(x) through the four types. -/
structure Pole (u v : Fin 4 → ℝ) (x₀ : ℝ) (ρ : Polynomial ℝ) : Prop where
  deg : ρ.natDegree ≤ 2
  pole : ρ.eval x₀ ≠ 0
  off : ∀ j, u j ≠ x₀
  on : ∀ j, (u j - x₀) * v j = ρ.eval (u j)

/-- The equation of the curve. -/
def equation (x₀ : ℝ) (ρ : Polynomial ℝ) (e : Fin 2 → ℝ) : ℝ := (e 0 - x₀) * e 1 - ρ.eval (e 0)

section
variable {u v : Fin 4 → ℝ} {x₀ : ℝ} {ρ : Polynomial ℝ}

theorem Pole.ne (H : Pole u v x₀ ρ) {e : Fin 2 → ℝ} (he : equation x₀ ρ e = 0) : e 0 ≠ x₀ := by
  intro k
  rw [equation, k, sub_self, zero_mul, zero_sub, neg_eq_zero] at he
  exact H.pole he

theorem Pole.low (H : Pole u v x₀ ρ) : equation x₀ ρ ∈ low 2 5 := by
  refine (LostTypical.low 2 5).sub_mem (x := fun e => (e 0 - x₀) * e 1) (y := fun e => ρ.eval (e 0))
    (low_mul (m := 2) (n := 3) ((LostTypical.low 2 2).sub_mem (low_coord 0) (low_const 2 x₀))
      (low_coord 1)) (low_mono ?_ (low_poly 0 ρ))
  have := H.deg
  simp only [Fin.val_zero]
  omega

/-- On the curve polynomials divided by a power of x - x₀ are shown. -/
theorem Pole.lift (H : Pole u v x₀ ρ) (Q : Polynomial ℝ) {D s n : ℕ} (hD : Q.natDegree ≤ D)
    (h1 : 2*(D-s) ≤ n) (h2 : 3*s ≤ n) : ∃ f ∈ LostTypical.low 2 n, ∀ e, equation x₀ ρ e = 0 →
      f e * (e 0 - x₀)^s = Q.eval (e 0) := by
  let ρ' := ρ.comp (Polynomial.X + Polynomial.C x₀)
  let Q' := Q.comp (Polynomial.X + Polynomial.C x₀)
  have d' (R : Polynomial ℝ) : (R.comp (Polynomial.X + Polynomial.C x₀)).natDegree = R.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have ev (R : Polynomial ℝ) (x : ℝ) :
      R.eval x = (R.comp (Polynomial.X + Polynomial.C x₀)).eval (x - x₀) := by simp
  have eρ (t : ℝ) : ρ'.eval t = ρ'.coeff 0 + ρ'.coeff 1 * t + ρ'.coeff 2 * t^2 := by
    rw [Polynomial.eval_eq_sum_range' (n := 3) (by rw [d']; have := H.deg; omega)]
    simp [Finset.sum_range_succ]
  have c0 : ρ'.coeff 0 ≠ 0 := by
    have := H.pole
    rw [ev, sub_self] at this
    rwa [Polynomial.coeff_zero_eq_eval_zero]
  let t (e : Fin 2 → ℝ) : ℝ := e 0 - x₀
  let y (e : Fin 2 → ℝ) : ℝ := (ρ'.coeff 0)⁻¹ * (e 1 - ρ'.coeff 1 - ρ'.coeff 2 * (e 0 - x₀))
  have ht : t ∈ LostTypical.low 2 2 := (LostTypical.low 2 2).sub_mem (low_coord 0) (low_const 2 x₀)
  have hy : y ∈ LostTypical.low 2 3 := (LostTypical.low 2 3).smul_mem _
    ((LostTypical.low 2 3).sub_mem ((LostTypical.low 2 3).sub_mem (low_coord 1) (low_const 3 _))
      ((LostTypical.low 2 3).smul_mem _ (low_mono (by norm_num) ht)))
  have ty (e : Fin 2 → ℝ) (he : equation x₀ ρ e = 0) : t e * y e = 1 := by
    have k : (e 0 - x₀) * e 1 = ρ'.eval (e 0 - x₀) := by
      rw [← ev]; exact sub_eq_zero.mp he
    rw [eρ] at k
    simp only [t, y]
    field_simp
    linear_combination k
  refine ⟨fun e => ∑ k ∈ range (D+1), Q'.coeff k * (if s ≤ k then t e ^ (k-s) else y e ^ (s-k)),
    low_sum _ fun k hk => (LostTypical.low 2 n).smul_mem _ ?_, fun e he => ?_⟩
  · have := Finset.mem_range.mp hk
    by_cases c : s ≤ k
    · simp only [c, if_true]
      exact low_mono (by omega) (low_pow ht _)
    · simp only [c, if_false]
      exact low_mono (by omega) (low_pow hy _)
  · rw [ev Q, Polynomial.eval_eq_sum_range' (n := D+1) (by rw [d']; omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
    congr 1
    change _ * t e ^ s = t e ^ k
    split_ifs with c
    · rw [← pow_add]; congr 1; omega
    · have : s = (s-k) + k := by omega
      conv_lhs => rw [this, pow_add, ← mul_assoc, Nat.add_sub_cancel]
      rw [← mul_pow, mul_comm (y e), ty e he, one_pow, one_mul]

/-- On the curve every function shown is a polynomial divided by (x - x₀)³. -/
theorem Pole.restrict (H : Pole u v x₀ ρ) {n D : ℕ} (hD : ∀ i j : ℕ, 2*i+3*j ≤ n → j ≤ 3 ∧ i+j+3 ≤ D)
    {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ LostTypical.low 2 n) : ∃ Q : Polynomial ℝ, Q.natDegree ≤ D ∧
      ∀ e, equation x₀ ρ e = 0 → f e * (e 0 - x₀)^3 = Q.eval (e 0) := by
  obtain ⟨R, hR, eR⟩ := hf
  refine ⟨∑ m ∈ R.support, Polynomial.C (R.coeff m) * (Polynomial.X ^ m 0 *
    (ρ ^ m 1 * (Polynomial.X - Polynomial.C x₀)^(3 - m 1))), ?_, fun e he => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have k := hD (m 0) (m 1) (by
      have := hR m hm
      simp only [mass, Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at this
      omega)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
    have h1 : (ρ ^ m 1).natDegree ≤ m 1 * 2 :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ H.deg)
    have h2 := Polynomial.natDegree_mul_le (p := ρ ^ m 1)
      (q := (Polynomial.X - Polynomial.C x₀)^(3 - m 1))
    rw [Polynomial.natDegree_pow (Polynomial.X - Polynomial.C x₀), Polynomial.natDegree_X_sub_C] at h2
    rw [Polynomial.natDegree_X_pow]
    omega
  · rw [eR, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have k := (hD (m 0) (m 1) (by
      have := hR m hm
      simp only [mass, Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at this
      omega)).1
    have z : (e 0 - x₀) * e 1 = ρ.eval (e 0) := sub_eq_zero.mp he
    simp only [Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub]
    rw [← z, mul_pow]
    have : (e 0 - x₀)^3 = (e 0 - x₀)^(m 1) * (e 0 - x₀)^(3 - m 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring

end

variable (p : Fin 4 → Simplex (Fin 3)) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
  (inj : Function.Injective fun j => place (r := 2) (p j).1 0) {x₀ : ℝ} {ρ : Polynomial ℝ}
  (H : Pole (fun j => place (r := 2) (p j).1 0) (fun j => place (r := 2) (p j).1 1) x₀ ρ)
include hw tw inj H

theorem on_curve (j : Fin 4) : equation x₀ ρ (place (r := 2) (p j).1) = 0 := sub_eq_zero.mpr (H.on j)

theorem curve_point {q : Simplex (Fin 3)} (hq : equation x₀ ρ (place (r := 2) q.1) = 0) {j : Fin 4}
    (hj : place (r := 2) q.1 0 = place (r := 2) (p j).1 0) :
    place (r := 2) q.1 = place (r := 2) (p j).1 := by
  funext i
  fin_cases i
  · exact hj
  · have h1 := sub_eq_zero.mp hq
    have h2 : (place (r := 2) (p j).1 0 - x₀) * place (r := 2) (p j).1 1 =
      ρ.eval (place (r := 2) (p j).1 0) := H.on j
    rw [hj, ← h2] at h1
    exact mul_left_cancel₀ (sub_ne_zero.mpr (H.off j)) h1

/-- Twelve trials always suffice. -/
theorem twelve : identifies ⊤ 12 (blend ⊤ p w) := by
  let u (j : Fin 4) : ℝ := place (r := 2) (p j).1 0
  let Q : Polynomial ℝ := ∏ j, (Polynomial.X - Polynomial.C (u j))
  have dQ : Q.natDegree ≤ 4 := by
    simp only [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp
  have eQ (x : ℝ) : Q.eval x = ∏ j, (x - u j) := by simp [Q, Polynomial.eval_prod]
  obtain ⟨f, hf, ef⟩ := H.lift Q (s := 2) (n := 6) dQ (by norm_num) (by norm_num)
  refine upper_on (r := 2) p hw tw (G := fun e => equation x₀ ρ e ^ 2) (F := fun e => f e ^ 2)
    (low_mono (by norm_num) (low_pow H.low 2)) (low_mono (by norm_num) (low_pow hf 2))
    (fun q => sq_nonneg _) (fun q _ => sq_nonneg _) (fun q => ?_)
    fun j => separate_by (r := 2) 0 (by norm_num) (fun j => place (r := 2) (p j).1) inj j
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := pow_eq_zero_iff two_ne_zero |>.mp h1
    have h2 := pow_eq_zero_iff two_ne_zero |>.mp h2
    have := ef _ h1
    rw [h2, zero_mul, eQ] at this
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp this.symm
    exact ⟨j, curve_point p hw tw inj H h1 (sub_eq_zero.mp hj)⟩
  · rintro ⟨j, hj⟩
    have h1 := on_curve p hw tw inj H j
    have := ef _ h1
    rw [eQ, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)] at this
    have k := (mul_eq_zero.mp this).resolve_right
      (pow_ne_zero 2 (sub_ne_zero.mpr (H.off j)))
    simp only [hj, h1, k]
    norm_num

/-- Ten trials suffice when the types on the curve lie on one side of the pole. -/
theorem ten {σ : ℝ} (hσ : σ ≠ 0) (side : ∀ q : Simplex (Fin 3), equation x₀ ρ (place (r := 2) q.1) = 0 →
      0 < σ * (place (r := 2) q.1 0 - x₀)) : identifies ⊤ 10 (blend ⊤ p w) := by
  let u (j : Fin 4) : ℝ := place (r := 2) (p j).1 0
  let Q : Polynomial ℝ := Polynomial.C σ * ∏ j, (Polynomial.X - Polynomial.C (u j))^2
  have dQ : Q.natDegree ≤ 8 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow 2]
    simp
  have eQ (x : ℝ) : Q.eval x = σ * ∏ j, (x - u j)^2 := by simp [Q, Polynomial.eval_prod]
  obtain ⟨f, hf, ef⟩ := H.lift Q (s := 3) (n := 10) dQ (by norm_num) (by norm_num)
  refine upper_on (r := 2) p hw tw (G := fun e => equation x₀ ρ e ^ 2) (F := f)
    (low_mono (by norm_num) (low_pow H.low 2)) hf
    (fun q => sq_nonneg _) (fun q hq => ?_) (fun q => ?_)
    fun j => separate_by (r := 2) 0 (by norm_num) (fun j => place (r := 2) (p j).1) inj j
  · have h1 := pow_eq_zero_iff two_ne_zero |>.mp hq
    have k := ef _ h1
    have s := side q h1
    rw [eQ] at k
    set t := place (r := 2) q.1 0 - x₀
    have a : 0 ≤ ∏ j, (place (r := 2) q.1 0 - u j)^2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have b : f (place (r := 2) q.1) * (σ*t)^3 = σ^4 * ∏ j, (place (r := 2) q.1 0 - u j)^2 := by
      linear_combination σ^3 * k
    by_contra neg
    rw [not_le] at neg
    have := mul_neg_of_neg_of_pos neg (pow_pos s 3)
    have : 0 ≤ σ^4 * ∏ j, (place (r := 2) q.1 0 - u j)^2 := mul_nonneg (by positivity) a
    linarith
  · constructor
    · rintro ⟨h1, h2⟩
      have h1 := pow_eq_zero_iff two_ne_zero |>.mp h1
      have := ef _ h1
      rw [h2, zero_mul, eQ] at this
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp this.symm).resolve_left hσ)
      exact ⟨j, curve_point p hw tw inj H h1 (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hj))⟩
    · rintro ⟨j, hj⟩
      have h1 := on_curve p hw tw inj H j
      have := ef _ h1
      rw [eQ, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [u]), mul_zero] at this
      have k := (mul_eq_zero.mp this).resolve_right
        (pow_ne_zero 3 (sub_ne_zero.mpr (H.off j)))
      simp only [hj, h1, k]
      norm_num

variable (int : ∀ j, Function.Injective (p j).1 ∧ ∀ i, 0 < (p j).1 i)
include int

theorem curve_near (j : Fin 4) : ∀ᶠ t in 𝓝 (place (r := 2) (p j).1 0), ∃ q : Simplex (Fin 3),
    equation x₀ ρ (place (r := 2) q.1) = 0 ∧ place (r := 2) q.1 0 = t := by
  let φ (t : ℝ) : Fin 2 → ℝ := ![t, ρ.eval t / (t - x₀)]
  have off := sub_ne_zero.mpr (H.off j)
  have c : ContinuousAt φ (place (r := 2) (p j).1 0) := by
    refine continuousAt_pi.mpr fun i => ?_
    fin_cases i
    · exact continuousAt_id
    · exact ((Polynomial.differentiable ρ).continuous.continuousAt).div
        (continuousAt_id.sub continuousAt_const) off
  have e : φ (place (r := 2) (p j).1 0) = place (r := 2) (p j).1 := by
    funext i
    fin_cases i
    · rfl
    · have : (place (r := 2) (p j).1 0 - x₀) * place (r := 2) (p j).1 1 =
        ρ.eval (place (r := 2) (p j).1 0) := H.on j
      change ρ.eval _ / _ = _
      rw [← this, mul_div_cancel_left₀ _ off]
      rfl
  have := c.tendsto
  rw [e] at this
  filter_upwards [this.eventually (place_nearby (r := 2) (p j) (int j).1 (int j).2),
    isOpen_ne.mem_nhds (H.off j)] with t ⟨q, hq⟩ ht
  refine ⟨q, ?_, by rw [hq]; rfl⟩
  rw [hq, equation]
  change (t - x₀) * (ρ.eval t / (t - x₀)) - ρ.eval t = 0
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ht), sub_self]

/-- A function that is nonnegative on the curve and zero at the types has double zeros. -/
theorem curve_double {f : (Fin 2 → ℝ) → ℝ} {Q : Polynomial ℝ}
    (hQ : ∀ e, equation x₀ ρ e = 0 → f e * (e 0 - x₀)^3 = Q.eval (e 0))
    (h1 : ∀ q : Simplex (Fin 3), equation x₀ ρ (place (r := 2) q.1) = 0 → 0 ≤ f (place (r := 2) q.1))
    (h2 : ∀ j, f (place (r := 2) (p j).1) = 0) (j : Fin 4) :
    (Polynomial.X - Polynomial.C (place (r := 2) (p j).1 0))^2 ∣ Q := by
  let s := place (r := 2) (p j).1 0 - x₀
  have s0 : s ≠ 0 := sub_ne_zero.mpr (H.off j)
  have z : Q.eval (place (r := 2) (p j).1 0) = 0 := by
    rw [← hQ _ (on_curve p hw tw inj H j), h2, zero_mul]
  have near : ∀ᶠ t in 𝓝 (place (r := 2) (p j).1 0), 0 < s * (t - x₀) := by
    have c : Continuous fun t : ℝ => s * (t - x₀) := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (by
      change 0 < s * s
      exact mul_self_pos.mpr s0))
  have := double_zero (G := Polynomial.C s * Q) (u := place (r := 2) (p j).1 0)
    (by rw [Polynomial.eval_mul, z, mul_zero]) (by
    filter_upwards [near, curve_near p hw tw inj H int j] with t ht ⟨q, hq, qt⟩
    have k := hQ _ hq
    have := h1 q hq
    rw [qt] at k
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← k]
    have e : s * (f (place (r := 2) q.1) * (t - x₀)^3) =
      f (place (r := 2) q.1) * ((s * (t - x₀)) * (t-x₀)^2) := by ring
    rw [e]; positivity)
  exact ((Polynomial.isUnit_C.mpr s0.isUnit).dvd_mul_left).mp this

theorem curve_other (j : Fin 4) {U : Set ℝ} (hU : U ∈ 𝓝 (place (r := 2) (p j).1 0)) :
    ∃ q : Simplex (Fin 3), equation x₀ ρ (place (r := 2) q.1) = 0 ∧ place (r := 2) q.1 0 ∈ U ∧
      ∀ i, place (r := 2) q.1 0 ≠ place (r := 2) (p i).1 0 := by
  have av : ∀ᶠ t in 𝓝[≠] (place (r := 2) (p j).1 0), ∀ i, t ≠ place (r := 2) (p i).1 0 := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases k : place (r := 2) (p j).1 0 = place (r := 2) (p i).1 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rwa [← k]
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds k)
  obtain ⟨t, ⟨⟨q, hq, qt⟩, tU⟩, ht⟩ := ((((curve_near p hw tw inj H int j).and hU).filter_mono
    nhdsWithin_le_nhds).and av).exists
  exact ⟨q, hq, qt ▸ tU, qt ▸ ht⟩

/-- Nine trials never suffice. -/
theorem not_nine : ¬ identifies ⊤ 9 (blend ⊤ p w) := by
  obtain ⟨z, hz, _, nz⟩ := curve_other p hw tw inj H int 0 Filter.univ_mem
  refine lower (r := 2) p hw tw {q | equation x₀ ρ (place (r := 2) q.1) = 0}
    (on_curve p hw tw inj H) (fun f hf h1 h2 q hq => ?_) (z := z) hz
    fun i k => nz i (congrFun k 0)
  obtain ⟨Q, dQ, eQ⟩ := H.restrict (D := 7) (by intro i j; omega) hf
  have Q0 : Q = 0 := many_double inj (by omega) (curve_double p hw tw inj H int eQ h1 h2)
  have := eQ _ hq
  rw [Q0, Polynomial.eval_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr (H.ne hq)))

/-- Eleven trials do not suffice when types on the curve lie on both sides of the pole. -/
theorem not_eleven {q₁ q₂ : Simplex (Fin 3)} (c₁ : equation x₀ ρ (place (r := 2) q₁.1) = 0)
    (c₂ : equation x₀ ρ (place (r := 2) q₂.1) = 0) (l : place (r := 2) q₁.1 0 < x₀)
    (g : x₀ < place (r := 2) q₂.1 0) : ¬ identifies ⊤ 11 (blend ⊤ p w) := by
  let u (j : Fin 4) : ℝ := place (r := 2) (p j).1 0
  have move (U : Set ℝ) (oU : IsOpen U) (q : Simplex (Fin 3))
      (hq : equation x₀ ρ (place (r := 2) q.1) = 0) (qU : place (r := 2) q.1 0 ∈ U) :
      ∃ q : Simplex (Fin 3), equation x₀ ρ (place (r := 2) q.1) = 0 ∧ place (r := 2) q.1 0 ∈ U ∧
        ∀ i, place (r := 2) q.1 0 ≠ u i := by
    by_cases k : ∃ j, place (r := 2) q.1 0 = u j
    · obtain ⟨j, hj⟩ := k
      exact curve_other p hw tw inj H int j (oU.mem_nhds (by rw [hj] at qU; exact qU))
    · exact ⟨q, hq, qU, not_exists.mp k⟩
  obtain ⟨z₁, k₁, l, n₁⟩ := move (Set.Iio x₀) isOpen_Iio q₁ c₁ l
  obtain ⟨z₂, k₂, g, n₂⟩ := move (Set.Ioi x₀) isOpen_Ioi q₂ c₂ g
  refine lower (r := 2) p hw tw {q | equation x₀ ρ (place (r := 2) q.1) = 0}
    (on_curve p hw tw inj H) (fun f hf h1 h2 q hq => ?_) (z := z₁) k₁
    fun i k => n₁ i (congrFun k 0)
  obtain ⟨Q, dQ, eQ⟩ := H.restrict (D := 8) (by intro i j; omega) hf
  have Q0 : Q = 0 := by
    have d : ∏ j, (Polynomial.X - Polynomial.C (u j))^2 ∣ Q := by
      refine Finset.prod_dvd_of_coprime (fun i _ j _ ne => ?_) fun j _ =>
        curve_double p hw tw inj H int eQ h1 h2 j
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr fun e => ne (inj e)).isUnit).pow
    obtain ⟨R, hR⟩ := d
    by_contra Q0
    have R0 : R ≠ 0 := fun k => Q0 (by rw [hR, k, mul_zero])
    have mon : (∏ j, (Polynomial.X - Polynomial.C (u j))^2).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow 2
    have dR : R.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hR
      rw [Polynomial.Monic.natDegree_mul' mon R0,
        Polynomial.natDegree_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow 2] at this
      simp at this
      omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp dR
    have c0 : c ≠ 0 := fun k => R0 (by rw [k, map_zero])
    have val (z : Simplex (Fin 3)) (k : equation x₀ ρ (place (r := 2) z.1) = 0)
        (n : ∀ i, place (r := 2) z.1 0 ≠ u i) : 0 ≤ c * (place (r := 2) z.1 0 - x₀) := by
      have e := eQ _ k
      have f0 := h1 z k
      rw [hR] at e
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at e
      have pp : 0 < ∏ j, (place (r := 2) z.1 0 - u j)^2 :=
        Finset.prod_pos fun j _ => by
          have := sub_ne_zero.mpr (n j)
          positivity
      set t := place (r := 2) z.1 0 - x₀
      have : 0 ≤ (c * t) * ∏ j, (place (r := 2) z.1 0 - u j)^2 := by
        have e2 : (c * t) * ∏ j, (place (r := 2) z.1 0 - u j)^2 =
          f (place (r := 2) z.1) * (t^2)^2 := by linear_combination -t * e
        rw [e2]; positivity
      exact nonneg_of_mul_nonneg_left this pp
    have a := val z₁ k₁ n₁
    have b := val z₂ k₂ n₂
    have l' : place (r := 2) z₁.1 0 - x₀ < 0 := sub_neg.mpr l
    have g' : 0 < place (r := 2) z₂.1 0 - x₀ := sub_pos.mpr g
    rcases lt_or_gt_of_ne c0 with c0 | c0
    · have := mul_neg_of_neg_of_pos c0 g'; linarith
    · have := mul_neg_of_pos_of_neg c0 l'; linarith
  have := eQ _ hq
  rw [Q0, Polynomial.eval_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr (H.ne hq)))

end FiniteMath.LostTypical
