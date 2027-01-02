module

public import Review.ExpansionReduceProof.Expose
public import Review.ExpansionTermsProof.ReductionLaw
public import Review.Tikhomirov.Nets.Matrix
public import Review.Tikhomirov.Compressible.Bridge
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-! # The cost of a large operator norm -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix MeasureTheory ProbabilityTheory ExpansionTermsReduction
open scoped Classical ENNReal

variable {m n d N : ℕ} {ρ δ : ℝ}

theorem letter_abs (a : Fin 3) : |letter a| ≤ 1 := by
  fin_cases a <;> simp [letter]

theorem letter_integral (h : IsLaw ρ δ) (k : Fin N) (c : ℝ) :
    ∫ y, c * letter (y k) ∂(rowLaw ρ δ N) = c * mean ρ δ := by
  have := entryLaw_prob h
  have h1 : MeasurePreserving (Function.eval k) (rowLaw ρ δ N) (entryLaw ρ δ) :=
    measurePreserving_eval (fun _ : Fin N => entryLaw ρ δ) k
  have h2 : ∫ y, letter (y k) ∂(rowLaw ρ δ N) = ∫ a, letter a ∂(entryLaw ρ δ) := by
    rw [← h1.map_eq, integral_map h1.aemeasurable (measurable_of_finite letter).aestronglyMeasurable]
  rw [integral_const_mul, h2, integral_fintype Integrable.of_finite, mean]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [measureReal_def, entryLaw_singleton, ENNReal.toReal_ofReal (entry_nonneg h _), smul_eq_mul]

/-- One side of Hoeffding's inequality for a unit vector of coefficients. -/
theorem one_tail (h : IsLaw ρ δ) {a : Fin N → ℝ} (ha : norm₂ a = 1) {t : ℝ} (ht : 0 ≤ t) :
    (rowLaw ρ δ N).real {y | t ≤ ∑ k, a k * (letter (y k) - mean ρ δ)} ≤ Real.exp (-t ^ 2 / 2) := by
  have := entryLaw_prob h
  have : IsProbabilityMeasure (rowLaw ρ δ N) := by unfold rowLaw; infer_instance
  let X : Fin N → (Fin N → Fin 3) → ℝ := fun k y => a k * letter (y k) - ∫ y, a k * letter (y k) ∂(rowLaw ρ δ N)
  have hi : iIndepFun X (rowLaw ρ δ N) :=
    iIndepFun_pi (μ := fun _ : Fin N => entryLaw ρ δ)
      (X := fun k b => a k * letter b - ∫ y, a k * letter (y k) ∂(rowLaw ρ δ N))
      fun k => (measurable_of_finite _).aemeasurable
  have hs (k : Fin N) : HasSubgaussianMGF (X k) ((‖|a k| - -|a k|‖₊ / 2) ^ 2) (rowLaw ρ δ N) := by
    refine hasSubgaussianMGF_of_mem_Icc (measurable_of_finite _).aemeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Set.mem_Icc, ← abs_le, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (letter_abs _)
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (s := univ) (fun k _ => hs k) ht
  have h2 : (2 * ((∑ k, (‖|a k| - -|a k|‖₊ / 2) ^ 2 : NNReal) : ℝ)) = 2 := by
    have h3 (k : Fin N) : (((‖|a k| - -|a k|‖₊ / 2) ^ 2 : NNReal) : ℝ) = a k ^ 2 := by
      push_cast
      rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← two_mul,
        mul_div_cancel_left₀ _ (two_ne_zero), sq_abs]
    rw [NNReal.coe_sum]
    simp only [h3]
    rw [← norm₂_sq, ha]
    norm_num
  rw [h2] at h1
  refine le_of_eq_of_le (congrArg _ ?_) h1
  ext y
  change t ≤ _ ↔ t ≤ _
  refine iff_of_eq (congrArg (t ≤ ·) (sum_congr rfl fun k _ => ?_))
  simp only [X]
  rw [letter_integral h, mul_sub]

theorem two_tails (h : IsLaw ρ δ) {a : Fin N → ℝ} (ha : norm₂ a = 1) {t : ℝ} (ht : 0 ≤ t) :
    wm ρ δ (fun y : Fin N → Fin 3 => t ≤ |∑ k, a k * (letter (y k) - mean ρ δ)|) ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have := entryLaw_prob h
  have : IsProbabilityMeasure (rowLaw ρ δ N) := by unfold rowLaw; infer_instance
  have ha' : norm₂ (-a) = 1 := by
    rw [← ha]
    simp [norm₂]
  rw [← rowLaw_event h]
  have h1 : {y : Fin N → Fin 3 | t ≤ |∑ k, a k * (letter (y k) - mean ρ δ)|} ⊆
      {y | t ≤ ∑ k, a k * (letter (y k) - mean ρ δ)} ∪
        {y | t ≤ ∑ k, (-a) k * (letter (y k) - mean ρ δ)} := by
    intro y hy
    have hy' : t ≤ |∑ k, a k * (letter (y k) - mean ρ δ)| := hy
    rcases le_abs.mp hy' with h2 | h2
    · exact Or.inl h2
    · refine Or.inr ?_
      change t ≤ _
      simpa [sum_neg_distrib] using h2
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  linarith [one_tail h ha ht, one_tail h ha' ht]

/-- Arrays as words. -/
theorem pr_word (ρ δ : ℝ) (P : (Fin (m * n) → Fin 3) → Prop) :
    pr ρ δ {x : Draw m n | P fun k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2} =
      wm ρ δ P := by
  let e : Draw m n ≃ (Fin (m * n) → Fin 3) :=
    ⟨fun x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
      fun y i j => y (finProdFinEquiv (i, j)), fun x => by
        funext i j
        simp only [Equiv.symm_apply_apply], fun y => by
        funext k
        exact congrArg y (finProdFinEquiv.apply_symm_apply k)⟩
  refine Fintype.sum_equiv e _ _ fun x => ite_iff Iff.rfl fun _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  change _ = entry ρ δ (x (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)
  rw [Equiv.symm_apply_apply]

theorem norm₂_eq_norm {ι : Type} [Fintype ι] (x : ι → ℝ) :
    norm₂ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := Tikhomirov.Compressible.l2norm_eq_norm x

/-- The two-sided tail of the centered form. -/
theorem bilinear {t : ℝ} (h : IsLaw ρ δ) (ht : 0 ≤ t) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : norm₂ u = 1) (hv : norm₂ v = 1) :
    pr ρ δ {x : Draw m n | t ≤ |∑ i, ∑ j, u i * (real x i j - mean ρ δ) * v j|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  let a : Fin (m * n) → ℝ := fun k => u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2
  have hsum (g : Fin m → Fin n → ℝ) : ∑ k : Fin (m * n),
      g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = ∑ i, ∑ j, g i j := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp
  have ha : norm₂ a = 1 := by
    rw [norm₂, Real.sqrt_eq_one]
    simp only [a, mul_pow]
    rw [hsum fun i j => u i ^ 2 * v j ^ 2, ← sum_mul_sum, ← norm₂_sq, ← norm₂_sq, hu, hv]
    norm_num
  refine le_of_eq_of_le ?_ (two_tails h ha ht)
  rw [← pr_word]
  congr 1
  ext x
  change t ≤ _ ↔ t ≤ _
  rw [hsum fun i j => u i * v j * (letter (x i j) - mean ρ δ)]
  refine iff_of_eq (congrArg (t ≤ |·|) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  rw [show real x i j = letter (x i j) from rfl]
  ring

theorem NormLe.of_nonneg {A : Matrix (Fin m) (Fin n) ℝ} {B : ℝ}
    (h : ∀ v, norm₂ v = 1 → norm₂ (A *ᵥ v) ≤ B) : NormLe A B := by
  intro v
  by_cases hv : v = 0
  · subst hv
    simp [norm₂]
  have hp := norm₂_pos hv
  have h1 := h ((norm₂ v)⁻¹ • v) (by
    rw [norm₂_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
  rw [Matrix.mulVec_smul, norm₂_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp] at h1
  linarith

/-- The nets. -/
theorem nets (hm : m ≤ n) : ∃ (U : Finset (Fin m → ℝ)) (V : Finset (Fin n → ℝ)),
    (∀ u ∈ U, norm₂ u = 1) ∧ (∀ v ∈ V, norm₂ v = 1) ∧
    (∀ x, norm₂ x = 1 → ∃ u ∈ U, norm₂ (x - u) ≤ 1/4) ∧
    (∀ x, norm₂ x = 1 → ∃ v ∈ V, norm₂ (x - v) ≤ 1/4) ∧ U.card * V.card ≤ 81 ^ n ∧
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (B : ℝ), 0 ≤ B →
      (∀ u ∈ U, ∀ v ∈ V, |∑ i, ∑ j, u i * A i j * v j| ≤ B) → NormLe A (2 * B) := by
  have key (k : ℕ) : ∃ U : Finset (EuclideanSpace ℝ (Fin k)), (∀ u ∈ U, ‖u‖ = 1) ∧
      U.card ≤ 9 ^ k ∧ ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → ∃ u ∈ U, ‖x - u‖ ≤ 1/4 := by
    obtain ⟨U, h1, h2, h3⟩ := Tikhomirov.Nets.exists_sphere_net_fin k (ε := 1/4) (by norm_num)
    refine ⟨U, h1, ?_, fun x hx => (h3 x hx).imp fun u hu => ⟨hu.1, hu.2.le⟩⟩
    rw [show (1 + 2 / (1/4) : ℝ) = 9 by norm_num] at h2
    exact_mod_cast h2
  obtain ⟨U, hU1, hU2, hU3⟩ := key m
  obtain ⟨V, hV1, hV2, hV3⟩ := key n
  have back {k : ℕ} (W : Finset (EuclideanSpace ℝ (Fin k)))
      (hW : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → ∃ u ∈ W, ‖x - u‖ ≤ 1/4) (x : Fin k → ℝ)
      (hx : norm₂ x = 1) : ∃ u ∈ W.image WithLp.ofLp, norm₂ (x - u) ≤ 1/4 := by
    rw [norm₂_eq_norm] at hx
    obtain ⟨u, hu, h1⟩ := hW _ hx
    refine ⟨u.ofLp, mem_image_of_mem _ hu, ?_⟩
    rw [norm₂_eq_norm]
    exact h1
  refine ⟨U.image WithLp.ofLp, V.image WithLp.ofLp, ?_, ?_, back U hU3, back V hV3, ?_,
    fun A B hB h => ?_⟩
  · intro u hu
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
    rw [norm₂_eq_norm]
    exact hU1 u' hu'
  · intro v hv
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
    rw [norm₂_eq_norm]
    exact hV1 v' hv'
  · calc _ ≤ 9 ^ m * 9 ^ n := Nat.mul_le_mul (card_image_le.trans hU2) (card_image_le.trans hV2)
      _ ≤ 9 ^ n * 9 ^ n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hm)
      _ = 81 ^ n := by rw [← mul_pow]; norm_num
  · intro v
    have h1 := Tikhomirov.Nets.norm_apply_le_two_mul_of_quarter_nets (Tikhomirov.Nets.euclideanCLM A)
      (N := V) (M := U) (K := B) hV3 hU3 hB (fun y hy w hw => ?_) (WithLp.toLp 2 v)
    · rw [norm₂_eq_norm, norm₂_eq_norm]
      exact h1
    · refine le_trans (le_abs_self _) ?_
      refine le_of_eq_of_le (congrArg _ ?_) (h _ (mem_image_of_mem _ hw) _ (mem_image_of_mem _ hy))
      exact Tikhomirov.Nets.inner_toEuclideanLin_eq_sum A y w

theorem mean_eq (ρ δ : ℝ) : mean ρ δ = 2 * (1 - ρ) * δ := by
  simp [mean, entry, letter, Fin.sum_univ_three]
  ring

theorem mean_abs (h : IsLaw ρ δ) : |mean ρ δ| ≤ 2 * |δ| := by
  rw [mean_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (by linarith [h.2.1] : (0 : ℝ) ≤ 1 - ρ)]
  have := abs_nonneg δ
  nlinarith [h.1]

/-- The bound for the mean matrix, tested on two vectors. -/
theorem mean_form {T : ℝ} (h : IsLaw ρ δ) (hT : (n : ℝ) * δ ^ 2 ≤ T) (hm : m ≤ n) :
    NormLe (Matrix.of fun (_ : Fin m) (_ : Fin n) => mean ρ δ) (2 * √(T * n)) := by
  intro v
  have h1 : norm₂ ((Matrix.of fun (_ : Fin m) (_ : Fin n) => mean ρ δ) *ᵥ v) ^ 2 =
      m * (mean ρ δ * ∑ j, v j) ^ 2 := by
    rw [norm₂_sq]
    simp [Matrix.mulVec, dotProduct, mul_sum]
  have h2 : (∑ j, v j) ^ 2 ≤ n * norm₂ v ^ 2 := by
    rw [norm₂_sq]
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => 1) v
    simpa using this
  have h3 : mean ρ δ ^ 2 ≤ 4 * δ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (mean_abs h) 2
    rw [sq_abs, mul_pow, sq_abs] at this
    linarith
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  refine (sq_le_sq₀ (norm₂_nonneg _) (mul_nonneg (by positivity) (norm₂_nonneg _))).mp ?_
  rw [h1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h4 : (m : ℝ) ≤ n := by exact_mod_cast hm
  have h5 : 0 ≤ norm₂ v ^ 2 := sq_nonneg _
  calc (m : ℝ) * (mean ρ δ ^ 2 * (∑ j, v j) ^ 2) ≤ n * ((4 * δ ^ 2) * (n * norm₂ v ^ 2)) := by gcongr
    _ = 4 * (n * δ ^ 2) * n * norm₂ v ^ 2 := by ring
    _ ≤ 4 * T * n * norm₂ v ^ 2 := by gcongr
    _ = _ := by ring

theorem norm₂_add_le {ι : Type} [Fintype ι] (x y : ι → ℝ) : norm₂ (x + y) ≤ norm₂ x + norm₂ y :=
  Tikhomirov.Compressible.l2norm_add_le x y

/-- The cost of a large operator norm. -/
theorem norm_large {T K : ℝ} (h : IsLaw ρ δ) (hT : (n : ℝ) * δ ^ 2 ≤ T) (hK : 2 * √T < K)
    (hm : m ≤ n) :
    pr ρ δ {x : Draw m n | ¬ NormLe (real x) (K * √n)} ≤
      2 * 81 ^ n * Real.exp (-(K - 2 * √T) ^ 2 * n / 8) := by
  obtain ⟨U, V, hU, hV, -, -, hUV, hnet⟩ := nets hm
  let t : ℝ := (K - 2 * √T) * √n / 2
  have ht : 0 ≤ t := by
    have : 0 ≤ K - 2 * √T := by linarith
    positivity
  have hcover : {x : Draw m n | ¬ NormLe (real x) (K * √n)} ⊆ {x | ∃ q ∈ U ×ˢ V,
      x ∈ {x : Draw m n | t ≤ |∑ i, ∑ j, q.1 i * (real x i j - mean ρ δ) * q.2 j|}} := by
    intro x hx
    by_contra hn
    refine hx fun v => ?_
    have h1 : NormLe (real x - Matrix.of fun _ _ => mean ρ δ) (2 * t) := by
      refine hnet _ _ ht fun u hu v hv => ?_
      by_contra h2
      exact hn ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, (not_le.mp h2).le⟩
    have h2 : real x *ᵥ v = (real x - Matrix.of fun _ _ => mean ρ δ) *ᵥ v +
        (Matrix.of fun _ _ => mean ρ δ) *ᵥ v := by
      rw [← Matrix.add_mulVec, sub_add_cancel]
    rw [h2]
    refine (norm₂_add_le _ _).trans ((add_le_add (h1 v) (mean_form h hT hm v)).trans_eq ?_)
    have hT0 : 0 ≤ T := le_trans (by positivity) hT
    rw [Real.sqrt_mul hT0]
    simp only [t]
    ring
  refine (pr_mono h hcover).trans ((pr_exists h _ _ (b := 2 * Real.exp (-t ^ 2 / 2))
    fun q hq => ?_).trans ?_)
  · obtain ⟨h1, h2⟩ := mem_product.mp hq
    exact bilinear h ht (hU _ h1) (hV _ h2)
  · rw [card_product]
    have h1 : (((U.card * V.card : ℕ)) : ℝ) ≤ 81 ^ n := by exact_mod_cast hUV
    have h2 : -t ^ 2 / 2 = -(K - 2 * √T) ^ 2 * n / 8 := by
      simp only [t]
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    rw [h2]
    calc _ ≤ (81 : ℝ) ^ n * (2 * Real.exp (-(K - 2 * √T) ^ 2 * n / 8)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

/-- A large constant makes this cost smaller than any prescribed base. -/
theorem norm_choice (T : ℝ) {z : ℝ} (hz : 0 < z) : ∃ K, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
    ∀ ρ δ : ℝ, IsLaw ρ δ → (n : ℝ) * δ ^ 2 ≤ T →
      pr ρ δ {x : Draw m n | ¬ NormLe (real x) (K * √n)} ≤ z ^ n := by
  -- the square of `s` is large enough
  let s : ℝ := 1 + 8 * |Real.log (z / 162)|
  have hs : 1 ≤ s := by
    have := abs_nonneg (Real.log (z / 162))
    simp only [s]
    linarith
  refine ⟨2 * √T + s, by linarith [Real.sqrt_nonneg T], eventually_atTop.mpr ⟨1, fun n hn1 m hm ρ δ h hT => ?_⟩⟩
  refine (norm_large h hT (by linarith) hm).trans ?_
  have h1 : Real.exp (-s ^ 2 / 8) ≤ z / 162 := by
    rw [← Real.exp_log (by positivity : 0 < z / 162)]
    refine Real.exp_le_exp.mpr ?_
    have h2 := neg_abs_le (Real.log (z / 162))
    have h3 : s ≤ s ^ 2 := by nlinarith
    have h4 : 8 * |Real.log (z / 162)| ≤ s := by simp only [s]; linarith
    linarith
  rw [add_sub_cancel_left]
  have h5 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
  calc 2 * 81 ^ n * Real.exp (-s ^ 2 * n / 8) = 2 * 81 ^ n * Real.exp (-s ^ 2 / 8) ^ n := by
        rw [← Real.exp_natCast_mul]
        ring_nf
    _ ≤ 2 ^ n * 81 ^ n * (z / 162) ^ n := by gcongr
    _ = z ^ n := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring

end FiniteMath.Verification.ExpansionReduceSteps
end
