module

public import Review.ExpansionReduceProof.Frame
public import Review.ExpansionReduceProof.Tests
public import Review.ExpansionReduceProof.Kernel

@[expose] public section

/-! # Nets of frames on few rows, the test on a net, and the frames that are not concentrated -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

/-- Extension of a matrix by zero rows. -/
def spread0 (e : Fin k ↪ Fin m) (P : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i l => Function.extend e (fun a => P a l) 0 i

theorem spread0_in (e : Fin k ↪ Fin m) (P : Matrix (Fin k) (Fin d) ℝ) (a : Fin k) (l : Fin d) :
    spread0 e P (e a) l = P a l :=
  e.injective.extend_apply (fun a => P a l) 0 a

theorem spread0_out (e : Fin k ↪ Fin m) (P : Matrix (Fin k) (Fin d) ℝ) {i : Fin m}
    (hi : i ∉ Set.range e) (l : Fin d) : spread0 e P i l = 0 :=
  Function.extend_apply' (f := e) (fun a => P a l) 0 i (by simpa using hi)

theorem spread0_gram (e : Fin k ↪ Fin m) (P : Matrix (Fin k) (Fin d) ℝ) :
    (spread0 e P)ᵀ * spread0 e P = Pᵀ * P := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_).symm
  · rw [Matrix.transpose_apply, spread0_out e P hi, zero_mul]
  · rw [Matrix.transpose_apply, Matrix.transpose_apply, spread0_in, spread0_in]

/-- One finite net for the frames with `k` rows, in the largest entry. -/
theorem small_net (k d : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset (Matrix (Fin k) (Fin d) ℝ),
    (∀ P ∈ F, Pᵀ * P = 1) ∧ ∀ P : Matrix (Fin k) (Fin d) ℝ, Pᵀ * P = 1 →
      ∃ P' ∈ F, ∀ i l, |P i l - P' i l| ≤ ε := by
  let Z : Set (Fin k → Fin d → ℝ) := {P | (Matrix.of P)ᵀ * Matrix.of P = 1}
  have hZ : Z ⊆ Metric.closedBall 0 1 := by
    intro P hP
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro l
    have h1 : ∑ i, P i l ^ 2 = 1 := by
      have h2 := congrFun (congrFun hP l) l
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
      rw [← h2]
      exact sum_congr rfl fun i _ => sq _
    rw [Real.norm_eq_abs]
    refine abs_le_one_iff_mul_self_le_one.mpr ?_
    rw [← sq, ← h1]
    exact single_le_sum (f := fun i => P i l ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  have hT : TotallyBounded Z := (isCompact_closedBall (0 : Fin k → Fin d → ℝ) 1).totallyBounded.subset hZ
  obtain ⟨t, ht, htf, hcover⟩ := Metric.finite_approx_of_totallyBounded hT ε hε
  refine ⟨htf.toFinset, fun P hP => ht (htf.mem_toFinset.mp hP), fun P hP => ?_⟩
  obtain ⟨P', hP', hd⟩ := Set.mem_iUnion₂.mp (hcover (show P ∈ Z from hP))
  refine ⟨P', htf.mem_toFinset.mpr hP', fun i l => ?_⟩
  have h1 := (dist_pi_lt_iff hε).mp ((dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hd) i) l
  rw [Real.dist_eq] at h1
  exact h1.le

/-- Frobenius nets of the frames on `S`. -/
theorem net_exists (s d : ℕ) {u : ℝ} (hu : 0 < u) : ∃ L : ℕ, ∀ (m : ℕ) (S : Finset (Fin m)),
    S.card ≤ s → ∃ F : Finset (Matrix (Fin m) (Fin d) ℝ), F.card ≤ L ∧
      (∀ P ∈ F, Pᵀ * P = 1 ∧ ∀ i ∉ S, P i = 0) ∧
      ∀ P : Matrix (Fin m) (Fin d) ℝ, Pᵀ * P = 1 → (∀ i ∉ S, P i = 0) →
        ∃ P' ∈ F, normF univ (P - P') ≤ u := by
  let ε : ℝ := u / (s * d + 1)
  have hε : 0 < ε := by positivity
  choose F hF1 hF2 using fun k => small_net k d hε
  refine ⟨∑ k ∈ range (s + 1), (F k).card, fun m S hS => ?_⟩
  let e : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
  have he (i : Fin m) : i ∈ Set.range e ↔ i ∈ S := by
    rw [← mem_coe, ← S.range_orderEmbOfFin rfl]
    rfl
  refine ⟨(F S.card).image (spread0 e), ?_, ?_, ?_⟩
  · refine card_image_le.trans ?_
    exact single_le_sum (f := fun k => (F k).card) (fun k _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hS))
  · intro P hP
    obtain ⟨P₀, hP₀, rfl⟩ := mem_image.mp hP
    refine ⟨(spread0_gram e P₀).trans (hF1 _ P₀ hP₀), fun i hi => funext fun l => ?_⟩
    exact spread0_out e P₀ (mt (he i).mp hi) l
  · intro P hP hPS
    let P₀ : Matrix (Fin S.card) (Fin d) ℝ := fun a l => P (e a) l
    have hPe : spread0 e P₀ = P := by
      ext i l
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        exact spread0_in e P₀ a l
      · rw [spread0_out e P₀ hi, hPS i (mt (he i).mpr hi)]
        rfl
    obtain ⟨P', hP', hclose⟩ := hF2 S.card P₀ (by rw [← spread0_gram e P₀, hPe, hP])
    refine ⟨spread0 e P', mem_image_of_mem _ hP', Real.sqrt_le_iff.mpr ⟨hu.le, ?_⟩⟩
    have h1 : ∑ i, ∑ l, (P - spread0 e P') i l ^ 2 = ∑ a, ∑ l, (P₀ a l - P' a l) ^ 2 := by
      refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun a => ?_).symm
      · refine sum_eq_zero fun l _ => ?_
        rw [Matrix.sub_apply, spread0_out e P' hi, hPS i (mt (he i).mpr hi)]
        simp
      · refine sum_congr rfl fun l _ => ?_
        rw [Matrix.sub_apply, spread0_in]
    rw [h1]
    have h2 : ∑ a, ∑ l, (P₀ a l - P' a l) ^ 2 ≤ ∑ _a : Fin S.card, ∑ _l : Fin d, ε ^ 2 := by
      refine sum_le_sum fun a _ => sum_le_sum fun l _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hclose a l) 2
    refine h2.trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (S.card : ℝ) ≤ s := by exact_mod_cast hS
    have h4 : u = (s * d + 1) * ε := by simp only [ε]; field_simp
    have h5 : (S.card : ℝ) * (d * ε ^ 2) ≤ s * (d * ε ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : (0 : ℝ) ≤ s * d := by positivity
    rw [h4, mul_pow]
    have h7 : (s * d : ℝ) ≤ (s * d + 1) ^ 2 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ε)
    linarith

/-- The test on one frame. -/
theorem frame_test {ρ δ r p l T : ℝ} (h : IsLaw ρ δ) (hr : 0 < r) (hp : 0 < p) (hp' : p < 1)
    (hl : 0 < l) (hl' : l < 1/2) (hT : T ^ 2 ≤ l * r ^ 2) {P : Matrix (Fin m) (Fin d) ℝ}
    (hP : close ρ δ r P 0 ≤ p) :
    pr ρ δ {x : Draw m n | normF univ (Pᵀ * real x) ≤ T * √n} ≤
      (Real.exp (entropy l) * p ^ (1 - l)) ^ n := by
  have h1 : {x : Draw m n | normF univ (Pᵀ * real x) ≤ T * √n} ⊆
      {x | ((univ.filter fun j => ¬ norm₂ (Pᵀ *ᵥ (fun i => letter (x i j)) - 0) ≤ r).card : ℝ) ≤ l * n} := by
    intro x hx
    have h2 : normF univ (Pᵀ * real x) ^ 2 ≤ T ^ 2 * n := by
      have := pow_le_pow_left₀ (normF_nonneg _ _) hx 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at this
    rw [normF_cols] at h2
    let W := univ.filter fun j => ¬ norm₂ (Pᵀ *ᵥ (fun i => letter (x i j)) - 0) ≤ r
    have h3 : (W.card : ℝ) * r ^ 2 ≤ T ^ 2 * n := by
      calc (W.card : ℝ) * r ^ 2 = ∑ j ∈ W, r ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ W, norm₂ (fun k => (Pᵀ * real x) k j) ^ 2 := sum_le_sum fun j hj => by
            have h4 := not_le.mp (mem_filter.mp hj).2
            rw [sub_zero] at h4
            exact pow_le_pow_left₀ hr.le h4.le 2
        _ ≤ ∑ j, norm₂ (fun k => (Pᵀ * real x) k j) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
        _ ≤ _ := h2
    change (W.card : ℝ) ≤ l * n
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < r ^ 2)
    have h5 := mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α := ℝ) n)
    linarith
  refine (pr_mono h h1).trans ((column_tests h (fun y : Fin m → Fin 3 =>
    norm₂ (Pᵀ *ᵥ (fun i => letter (y i)) - 0) ≤ r) hp hp' hP hl hl' (le_refl n)).trans_eq ?_)
  rw [mul_pow, ← Real.exp_natCast_mul, show (n : ℝ) - l * n = (1 - l) * n by ring,
    Real.rpow_mul_natCast hp.le]

/-- The test on a bounded number of net points. -/
theorem net_test (h : Regime ρ δ) (j d : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ F : Finset (Matrix (Fin (n - j)) (Fin d) ℝ),
      F.card ≤ L → (∀ P ∈ F, Pᵀ * P = 1) →
        pr (ρ n) (δ n) {x : Draw (n - j) n | ∃ P ∈ F, normF univ (Pᵀ * real x) ≤ t * K * √n} ≤
          ((1/2) ^ d + ε) ^ n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun L => Eventually.of_forall fun n F _ _ => ?_⟩
    refine (pr_le_one (h.law n) _).trans (one_le_pow₀ ?_)
    rw [pow_zero]
    linarith
  have hhalf : (1/2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨p, hp1, hp2⟩ := exists_between (lt_min hhalf (by linarith : (1/2 : ℝ) ^ d < (1/2) ^ d + ε))
  obtain ⟨hp3, hp4⟩ := lt_min_iff.mp hp2
  have hp : 0 < p := lt_trans (by positivity) hp1
  obtain ⟨l, hl, hl', hlp⟩ := entropy_choice hp hp4
  obtain ⟨r, hr, hframes⟩ := frames d
  let t : ℝ := √l * r / K
  refine ⟨t, by positivity, fun L => ?_⟩
  have hb : 0 ≤ Real.exp (entropy l) * p ^ (1 - l) := by positivity
  filter_upwards [large h d hp1, poly_absorb hb hlp L 0] with n h1 h2 F hF hFP
  have hl0 := h.law n
  refine (pr_exists hl0 F (fun P => {x : Draw (n - j) n | normF univ (Pᵀ * real x) ≤ t * K * √n})
    (b := (Real.exp (entropy l) * p ^ (1 - l)) ^ n) fun P hP => ?_).trans (le_trans ?_ h2)
  · refine frame_test hl0 hr hp hp3 hl hl' ?_ ?_
    · simp only [t]
      rw [div_mul_cancel₀ _ hK.ne', mul_pow, Real.sq_sqrt hl.le]
    · exact ((hframes _ _ hl0 h1.1 h1.2.1 _ P (hFP P hP) r hr le_rfl 0).1).trans h1.2.2
  · rw [pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (by positivity)

/-- The frames that are not concentrated on a bounded set of rows, by Lemmas 3 and 4. -/
theorem far (h : Regime ρ δ) (j d : ℕ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (s : ℕ) (ν₀ : ℝ), 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀,
      ∀ᶠ n : ℕ in atTop, pr (ρ n) (δ n) {x : Draw (n - j) n |
        ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧ Qᵀ * real x = 0 ∧ Thin α ν Q ∧
          ∀ S : Finset (Fin (n - j)), S.card ≤ s → τ < normF Sᶜ Q} ≤ ((1/2) ^ (d + 1) + ε) ^ n := by
  obtain ⟨r₀, hr₀, hframes⟩ := frames d
  obtain ⟨D, hD⟩ := scalar (by positivity : (0 : ℝ) < (1/2) ^ (d + 1))
  have hD0 : 0 < D := zero_lt_one.trans_le hD.1
  let r : ℝ := min r₀ (τ / (√d * D + 1))
  have hr : 0 < r := by positivity
  have hrτ : √d * D * r < τ := by
    have h1 : r * (√d * D + 1) ≤ τ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  obtain ⟨T, hT⟩ := h.bias
  obtain ⟨ν₀, hν₀, hker⟩ := one_kernel d T hr (by positivity : (0 : ℝ) ≤ (1/2) ^ (d + 1)) hε
  refine ⟨⌈(d : ℝ) / r ^ 2⌉₊, ν₀, hν₀, fun ν hν hν' => ?_⟩
  obtain ⟨α₀, hα₀, hker⟩ := hker ν hν hν'
  refine ⟨α₀, hα₀, fun α hα => ?_⟩
  filter_upwards [hker α hα j, large h d (lt_add_one ((1/2 : ℝ) ^ d)), eventually_ge_atTop j] with
    n h1 h2 h3
  let C : Set (Matrix (Fin (n - j)) (Fin d) ℝ) := {Q | Qᵀ * Q = 1 ∧
    ∀ S : Finset (Fin (n - j)), S.card ≤ ⌈(d : ℝ) / r ^ 2⌉₊ → τ < normF Sᶜ Q}
  refine (pr_mono (h.law n) ?_).trans (h1 _ _ (h.law n) (hT n) (n - j) n (Nat.sub_le _ _) (by omega)
    le_rfl (by omega) C fun Q hQ => ⟨hQ.1, ?_⟩)
  · rintro x ⟨Q, hQ1, hQ2, hQ3, hQ4⟩
    exact ⟨Q, ⟨hQ1, hQ4⟩, hQ2, hQ3⟩
  · by_contra hn
    obtain ⟨S, hS1, hS2⟩ := (hframes _ _ (h.law n) h2.1 h2.2.1 _ Q hQ.1 r hr (min_le_left _ _) 0).2 D hD
      (not_le.mp hn)
    have h4 := hQ.2 S (by exact_mod_cast hS1.trans (Nat.le_ceil _))
    exact absurd (h4.trans_le hS2) (not_lt.mpr hrτ.le)

end FiniteMath.Verification.ExpansionReduceSteps
end
