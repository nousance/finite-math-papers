module

public import Review.ExpansionTermsProof.ReductionLaw
public import Review.ExpansionTermsProof.ReductionScalar

@[expose] public section

/-! # Orthonormal frames: a uniform atom bound and localization -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module
open scoped Classical Matrix

variable {N d k : ℕ} {ρ δ r : ℝ}

theorem norm₂_nonneg {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ norm₂ x := Real.sqrt_nonneg _

theorem norm₂_sq {ι : Type} [Fintype ι] (x : ι → ℝ) : norm₂ x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem dot_le {ι : Type} [Fintype ι] (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ norm₂ x * norm₂ y := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm₂_nonneg x) (norm₂_nonneg y))
  rw [mul_pow, norm₂_sq, norm₂_sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm₂_smul {ι : Type} [Fintype ι] (c : ℝ) (x : ι → ℝ) : norm₂ (c • x) = |c| * norm₂ x := by
  rw [norm₂, norm₂, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]

theorem norm₂_pos {ι : Type} [Fintype ι] {x : ι → ℝ} (h : x ≠ 0) : 0 < norm₂ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : x i ≠ 0 := hi
  exact Real.sqrt_pos.mpr (sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ _, by positivity⟩)

theorem close_eq (ρ δ r : ℝ) (Q : Matrix (Fin N) (Fin d) ℝ) (z : Fin d → ℝ) :
    close ρ δ r Q z = wm ρ δ fun y => norm₂ (Qᵀ *ᵥ (fun i => letter (y i)) - z) ≤ r := rfl

/-- An orthonormal frame preserves the norm. -/
theorem frame_norm {Q : Matrix (Fin N) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (w : Fin d → ℝ) :
    norm₂ (Q *ᵥ w) = norm₂ w := by
  have h1 : ∀ {ι : Type} [Fintype ι] (x : ι → ℝ), norm₂ x = √(x ⬝ᵥ x) := by
    intro ι _ x
    rw [norm₂]
    congr 1
    exact sum_congr rfl fun i _ => sq _
  rw [h1, h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

/-- A unit vector orthogonal to fewer than `d` given vectors. -/
theorem exists_unit (hk : k < d) (v : Fin k → Fin d → ℝ) :
    ∃ w : Fin d → ℝ, norm₂ w = 1 ∧ ∀ b, w ⬝ᵥ v b = 0 := by
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) := (Matrix.of v).mulVecLin
  have hf : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).mp hf
  refine ⟨(norm₂ x)⁻¹ • x, ?_, fun b => ?_⟩
  · rw [norm₂_smul, abs_of_pos (inv_pos.mpr (norm₂_pos h0)), inv_mul_cancel₀ (norm₂_pos h0).ne']
  · have h1 : v b ⬝ᵥ x = 0 := congrFun (LinearMap.mem_ker.mp hx) b
    rw [smul_dotProduct, dotProduct_comm, h1, smul_zero]

/-- Some row has a large component in every direction. -/
theorem exists_large {D : ℝ} (hD : Scalar ((1/2) ^ (d + 1)) D) (h : IsLaw ρ δ)
    (hs : 1/2 ≤ spread ρ δ) {Q : Matrix (Fin N) (Fin d) ℝ}
    (hQ : ∀ w, norm₂ w = 1 → 1/2 ≤ norm₂ (Q *ᵥ w)) (hr : 0 < r)
    (hDr : 2 * D * r < 1) {z : Fin d → ℝ} (hq : (1/2) ^ (d + 1) < close ρ δ r Q z)
    {w : Fin d → ℝ} (hw : norm₂ w = 1) : ∃ i, 1 / (2 * D) ≤ |w ⬝ᵥ Q i| := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD.1
  have h1 : (1/2) ^ (d + 1) < wm ρ δ fun y : Fin N → Fin 3 =>
      |∑ i, (Q *ᵥ w) i * letter (y i) - w ⬝ᵥ z| ≤ r := by
    refine hq.trans_le (wm_mono h fun y hy => ?_)
    have h2 : ∑ i, (Q *ᵥ w) i * letter (y i) - w ⬝ᵥ z =
        w ⬝ᵥ (Qᵀ *ᵥ (fun i => letter (y i)) - z) := by
      rw [dotProduct_sub, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rfl
    rw [h2]
    refine (dot_le _ _).trans ?_
    rwa [hw, one_mul]
  have h3 := scalar_words hD h hs _ _ hr h1
  have hlow := hQ w hw
  by_contra hn
  push Not at hn
  have h4 : ‖Q *ᵥ w‖ < 1 / (2 * D) := by
    refine (pi_norm_lt_iff (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs, show (Q *ᵥ w) i = w ⬝ᵥ Q i from dotProduct_comm _ _]
    exact hn i
  have h5 : D * max r ‖Q *ᵥ w‖ < 1/2 := by
    rw [mul_max_of_nonneg _ _ hD0.le]
    refine max_lt (by linarith) ?_
    calc D * ‖Q *ᵥ w‖ < D * (1 / (2 * D)) := mul_lt_mul_of_pos_left h4 hD0
      _ = 1/2 := by field_simp
  linarith

/-- Rows and directions in triangular position. -/
theorem triangular {c : ℝ} {Q : Matrix (Fin N) (Fin d) ℝ}
    (h : ∀ w : Fin d → ℝ, norm₂ w = 1 → ∃ i, c ≤ |w ⬝ᵥ Q i|) (hk : k ≤ d) :
    ∃ (p : Fin k → Fin N) (w : Fin k → Fin d → ℝ), (∀ a, norm₂ (w a) = 1) ∧
      (∀ a b, b < a → w a ⬝ᵥ Q (p b) = 0) ∧ ∀ a, c ≤ |w a ⬝ᵥ Q (p a)| := by
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ k ih =>
    obtain ⟨p, w, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨u, hu, hu'⟩ := exists_unit (by omega : k < d) fun b => Q (p b)
    obtain ⟨i, hi⟩ := h u hu
    refine ⟨Fin.snoc p i, Fin.snoc w u, fun a => ?_, fun a b => ?_, fun a => ?_⟩
    · induction a using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast a => rw [Fin.snoc_castSucc]; exact h1 a
    · induction b using Fin.lastCases with
      | last => exact fun hab => absurd hab (not_lt.mpr (Fin.le_last a))
      | cast b =>
        rw [Fin.snoc_castSucc]
        induction a using Fin.lastCases with
        | last => intro _; rw [Fin.snoc_last]; exact hu' b
        | cast a => intro hab; rw [Fin.snoc_castSucc]; exact h2 a b (Fin.castSucc_lt_castSucc_iff.mp hab)
    · induction a using Fin.lastCases with
      | last => rwa [Fin.snoc_last, Fin.snoc_last]
      | cast a => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h3 a

theorem letter_gap {a b : Fin 3} (h : a ≠ b) : 1 ≤ |letter a - letter b| := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | norm_num [letter]

/-- The atom bound at a radius below `1/(4D)`. The columns need not be exactly orthonormal. -/
theorem close_le {D : ℝ} (hD : Scalar ((1/2) ^ (d + 1)) D) (h : IsLaw ρ δ)
    (hs : 1/2 ≤ spread ρ δ) (ha : (1/2) ^ (d + 1) < atom ρ δ ^ d)
    {Q : Matrix (Fin N) (Fin d) ℝ} (hQ : ∀ w, norm₂ w = 1 → 1/2 ≤ norm₂ (Q *ᵥ w)) (hr : 0 < r)
    (hDr : 4 * D * r < 1) (z : Fin d → ℝ) : close ρ δ r Q z ≤ atom ρ δ ^ d := by
  by_cases hq : (1/2) ^ (d + 1) < close ρ δ r Q z
  swap
  · exact (not_lt.mp hq).trans ha.le
  have hD0 : 0 < D := zero_lt_one.trans_le hD.1
  have hDr' : 2 * D * r < 1 := by nlinarith [mul_pos hD0 hr]
  obtain ⟨p, w, h1, h2, h3⟩ := triangular
    (fun w hw => exists_large hD h hs hQ hr hDr' hq hw) (le_refl d)
  have hc : 0 < 1 / (2 * D) := by positivity
  have hp : Function.Injective p := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | he | hlt
    · have := h3 b
      rw [← hab, h2 b a hlt, abs_zero] at this
      linarith
    · exact he
    · have := h3 a
      rw [hab, h2 a b hlt, abs_zero] at this
      linarith
  refine wm_pivot h ⟨p, hp⟩ _ fun y y' hy hy' he => ?_
  by_contra hne
  let c : Fin N → ℝ := fun i => letter (y i) - letter (y' i)
  have hbad : (univ.filter fun a => y (p a) ≠ y' (p a)).Nonempty := by
    by_contra hn
    refine hne (funext fun i => ?_)
    by_cases hi : i ∈ Set.range p
    · obtain ⟨a, rfl⟩ := hi
      by_contra hne'
      exact hn ⟨a, mem_filter.mpr ⟨mem_univ _, hne'⟩⟩
    · exact he i hi
  let a := (univ.filter fun a => y (p a) ≠ y' (p a)).max' hbad
  have ha1 : y (p a) ≠ y' (p a) := (mem_filter.mp (max'_mem _ hbad)).2
  have ha2 (b) (hb : a < b) : y (p b) = y' (p b) := by
    by_contra hn
    exact absurd (le_max' _ b (mem_filter.mpr ⟨mem_univ _, hn⟩)) (not_le.mpr hb)
  have h4 : w a ⬝ᵥ (Qᵀ *ᵥ c) = c (p a) * (w a ⬝ᵥ Q (p a)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    change ∑ i, (Q *ᵥ w a) i * c i = _
    have h5 (i : Fin N) : (Q *ᵥ w a) i = w a ⬝ᵥ Q i := dotProduct_comm _ _
    simp only [h5]
    rw [← Fintype.sum_of_injective p hp (fun b => (w a ⬝ᵥ Q (p b)) * c (p b)) _ ?_ fun _ => rfl,
      sum_eq_single a]
    · ring
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with hb | hb
      · rw [h2 a b hb, zero_mul]
      · rw [show c (p b) = 0 by simp only [c]; rw [ha2 b hb, sub_self], mul_zero]
    · simp
    · intro i hi
      rw [show c i = 0 by simp only [c]; rw [he i hi, sub_self], mul_zero]
  have h6 : |w a ⬝ᵥ (Qᵀ *ᵥ c)| ≤ r + r := by
    have h7 : Qᵀ *ᵥ c = (Qᵀ *ᵥ (fun i => letter (y i)) - z) - (Qᵀ *ᵥ (fun i => letter (y' i)) - z) := by
      rw [show c = (fun i => letter (y i)) - fun i => letter (y' i) from rfl, Matrix.mulVec_sub]
      abel
    rw [h7, dotProduct_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (dot_le _ _).trans (by rw [h1 a, one_mul]; exact hy)
    · exact (dot_le _ _).trans (by rw [h1 a, one_mul]; exact hy')
  rw [h4, abs_mul] at h6
  have h8 : 1 / (2 * D) ≤ |c (p a)| * |w a ⬝ᵥ Q (p a)| :=
    (h3 a).trans (le_mul_of_one_le_left (abs_nonneg _) (letter_gap ha1))
  have h9 : 1 / (2 * D) ≤ 2 * r := by linarith
  rw [div_le_iff₀ (by positivity)] at h9
  linarith

/-- Localization of a frame with a large concentration. -/
theorem localize {D : ℝ} (hD : Scalar ((1/2) ^ (d + 1)) D) (h : IsLaw ρ δ)
    (hs : 1/2 ≤ spread ρ δ) {Q : Matrix (Fin N) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (hr : 0 < r)
    {z : Fin d → ℝ} (hq : (1/2) ^ (d + 1) < close ρ δ r Q z) :
    ∃ S : Finset (Fin N), (S.card : ℝ) ≤ d / r ^ 2 ∧
      √(∑ i ∈ Sᶜ, ∑ k, Q i k ^ 2) ≤ √d * D * r := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD.1
  let S := univ.filter fun i => r < norm₂ (Q i)
  have htrace : ∑ i, ∑ k, Q i k ^ 2 = d := by
    rw [sum_comm]
    have h1 (k : Fin d) : ∑ i, Q i k ^ 2 = 1 := by
      have := congrFun (congrFun hQ k) k
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      rw [← this]
      exact sum_congr rfl fun i _ => sq _
    simp [h1]
  refine ⟨S, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), ← htrace]
    calc (S.card : ℝ) * r ^ 2 = ∑ i ∈ S, r ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ∑ k, Q i k ^ 2 := sum_le_sum fun i hi => by
          rw [← norm₂_sq]
          exact pow_le_pow_left₀ hr.le (mem_filter.mp hi).2.le 2
      _ ≤ ∑ i, ∑ k, Q i k ^ 2 := sum_le_univ_sum_of_nonneg fun i =>
          sum_nonneg fun k _ => sq_nonneg _
  · obtain ⟨a, ha⟩ := exists_fix h S fun y => norm₂ (Qᵀ *ᵥ (fun i => letter (y i)) - z) ≤ r
    have ha' := hq.trans_le ha
    have hdir (k : Fin d) : ∑ i ∈ Sᶜ, Q i k ^ 2 ≤ (D * r) ^ 2 := by
      let u : Fin N → ℝ := fun i => if i ∈ S then 0 else Q i k
      have h1 : (1/2) ^ (d + 1) < wm ρ δ fun y : Fin N → Fin 3 =>
          |∑ i, u i * letter (y i) - (z k - ∑ i ∈ S, Q i k * letter (a i))| ≤ r := by
        refine ha'.trans_le (wm_mono h fun y hy => ?_)
        have h2 : ∑ i, u i * letter (y i) - (z k - ∑ i ∈ S, Q i k * letter (a i)) =
            (Qᵀ *ᵥ (fun i => letter (mix S a y i)) - z) k := by
          have h3 : (Qᵀ *ᵥ (fun i => letter (mix S a y i))) k =
              ∑ i ∈ S, Q i k * letter (a i) + ∑ i, u i * letter (y i) := by
            change ∑ i, Q i k * letter (mix S a y i) = _
            rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S)]
            congr 1
            · rw [filter_mem_eq_inter, univ_inter]
              exact sum_congr rfl fun i hi => by simp [mix, hi]
            · rw [sum_filter]
              refine sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ S <;> simp [u, mix, hi]
          rw [Pi.sub_apply, h3]
          ring
        rw [h2]
        refine le_trans ?_ hy
        refine Real.abs_le_sqrt ?_
        exact single_le_sum (f := fun k => (Qᵀ *ᵥ (fun i => letter (mix S a y i)) - z) k ^ 2)
          (fun k _ => sq_nonneg _) (mem_univ k)
      have h2 := scalar_words hD h hs u _ hr h1
      have h3 : ‖u‖ ≤ r := by
        refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
        by_cases hi : i ∈ S
        · simp [u, hi, hr.le]
        · simp only [u, ite_eq_right hi, Real.norm_eq_abs]
          have h4 : norm₂ (Q i) ≤ r := not_lt.mp fun hn => hi (mem_filter.mpr ⟨mem_univ _, hn⟩)
          refine le_trans (Real.abs_le_sqrt ?_) h4
          exact single_le_sum (f := fun k => Q i k ^ 2) (fun k _ => sq_nonneg _) (mem_univ k)
      rw [max_eq_left h3] at h2
      have h5 : ∑ i ∈ Sᶜ, Q i k ^ 2 = norm₂ u ^ 2 := by
        rw [norm₂_sq, ← sum_subset (subset_univ Sᶜ)]
        · exact sum_congr rfl fun i hi => by simp [u, mem_compl.mp hi]
        · intro i _ hi
          simp [u, not_not.mp (mt mem_compl.mpr hi)]
      rw [h5]
      exact pow_le_pow_left₀ (norm₂_nonneg _) h2 2
    rw [sum_comm]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine (sum_le_card_nsmul _ _ _ fun k _ => hdir k).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, mul_pow (√(d : ℝ)), Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Lemma 3. -/
theorem frames (d : ℕ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ δ : ℝ, IsLaw ρ δ → 1/2 ≤ spread ρ δ →
    (1/2) ^ (d + 1) < atom ρ δ ^ d → ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin d) ℝ), Qᵀ * Q = 1 →
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ z : Fin d → ℝ, close ρ δ r Q z ≤ atom ρ δ ^ d ∧
      ∀ D, Scalar ((1/2) ^ (d + 1)) D → (1/2) ^ (d + 1) < close ρ δ r Q z →
        ∃ S : Finset (Fin N), (S.card : ℝ) ≤ d / r ^ 2 ∧
          √(∑ i ∈ Sᶜ, ∑ k, Q i k ^ 2) ≤ √d * D * r := by
  obtain ⟨D, hD⟩ := scalar (by positivity : (0 : ℝ) < (1/2) ^ (d + 1))
  have hD0 : 0 < D := zero_lt_one.trans_le hD.1
  refine ⟨1 / (8 * D), by positivity, fun ρ δ h hs ha N Q hQ r hr hr0 z => ⟨?_, ?_⟩⟩
  · refine close_le hD h hs ha (fun w hw => ?_) hr ?_ z
    · rw [frame_norm hQ, hw]
      norm_num
    have := mul_le_mul_of_nonneg_left hr0 (by positivity : 0 ≤ 4 * D)
    rw [show 4 * D * (1 / (8 * D)) = 1/2 by field_simp; norm_num] at this
    linarith
  · exact fun D hD hq => localize hD h hs hQ hr hq

end FiniteMath.Verification.ExpansionTermsReduction
end
