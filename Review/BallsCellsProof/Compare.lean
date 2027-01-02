module

public import Review.BallsCellsProof.Slice

@[expose] public section

/-! The weights of the lattice points of a slice, compared with the Gaussian mass. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal MeasureTheory
open scoped Classical ENNReal

variable {ι F : Type} [Fintype ι] [Fintype F]

/-- A slice: counts N y for the lattice points y of Y, with means M, given by a linear map L. -/
structure Slice (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (s : ι → ℝ) (z : F → ℝ) (Y : Finset (F → ℤ)) (N : (F → ℤ) → ι → ℕ)
    (S H R δ : ℝ) : Prop where
  M_pos : ∀ i, 0 < M i
  M_le : ∀ i, M i ≤ S
  S_pos : 0 < S
  H_nonneg : 0 ≤ H
  L_le : ∀ u : F → ℝ, (∀ f, |u f| ≤ 1) → ∀ i, |L u i| ≤ H
  s_le : ∀ i, |s i| ≤ H
  counts : ∀ y ∈ Y, ∀ i, (N y i : ℝ) = M i + L ((fun f => (y f : ℝ)) - z) i + s i
  full : ∀ y : F → ℤ, (∀ i, 0 ≤ M i + L ((fun f => (y f : ℝ)) - z) i + s i) → y ∈ Y
  R_le : ∀ i, R ≤ M i / 2
  H_le : 4 * H ≤ R
  err : ∑ i, (2 / M i + 4 * R ^ 3 / M i ^ 2 + R / M i + 4 * H * R / M i) ≤ δ

variable {M : ι → ℝ} {L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)} {s : ι → ℝ} {z : F → ℝ} {Y : Finset (F → ℤ)} {N : (F → ℤ) → ι → ℕ} {S H R δ : ℝ}

/-- The weight of a lattice point. -/
def wt (M : ι → ℝ) (N : (F → ℤ) → ι → ℕ) (y : F → ℤ) : ℝ := Real.exp (∑ i, lw (M i) (N y i))

def con (M : ι → ℝ) : ℝ := ∑ i, base (M i)

/-- The deviation of the counts from their means. -/
def dev (M : ι → ℝ) (N : (F → ℤ) → ι → ℕ) (y : F → ℤ) : ι → ℝ := fun i => N y i - M i

lemma cell_dev (h : Slice M L s z Y N S H R δ) {y : F → ℤ} (hy : y ∈ Y) {t : F → ℝ} (ht : t ∈ cell y) (i : ι) :
    |dev M N y i - L (t - z) i| ≤ 2 * H := by
  have e : dev M N y i - L (t - z) i = L ((fun f => (y f : ℝ)) - t) i + s i := by
    unfold dev
    rw [h.counts y hy i]
    have : (fun f => (y f : ℝ)) - t = ((fun f => (y f : ℝ)) - z) - (t - z) := by abel
    rw [this, map_sub L _ (t - z)]; simp only [Pi.sub_apply]; ring
  rw [e]
  have h1 : |L ((fun f => (y f : ℝ)) - t) i| ≤ H := by
    refine h.L_le _ (fun f => ?_) i
    have : ⌊t f⌋ = y f := ht f
    have h3 := Int.floor_le (t f)
    have h4 := Int.lt_floor_add_one (t f)
    rw [this] at h3 h4
    simp only [Pi.sub_apply]
    rw [abs_le]; constructor <;> linarith
  exact (abs_add_le _ _).trans (by have := h.s_le i; linarith)

lemma weight_near (h : Slice M L s z Y N S H R δ) {y : F → ℤ} (hy : y ∈ Y) {t : F → ℝ} (ht : t ∈ cell y)
    (hR : ∀ i, |dev M N y i| ≤ R) : |(∑ i, lw (M i) (N y i)) - (con M - quad M L (t - z))| ≤ δ := by
  have R0 : 0 ≤ R := by have := h.H_nonneg; have := h.H_le; linarith
  refine le_trans ?_ h.err
  unfold con quad
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hM := h.M_pos i
  have h1 := lw_near (N := N y i) hM ((hR i).trans (h.R_le i)) (by unfold dev; ring)
  have h2 := cell_dev h hy ht i
  obtain ⟨x, hx⟩ : ∃ x, x = dev M N y i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = L (t - z) i := ⟨_, rfl⟩
  have h3 := hR i
  rw [← hx] at h1 h2 h3
  rw [← hw] at h2 ⊢
  have h4 : |x ^ 2 / (2 * M i) - w ^ 2 / (2 * M i)| ≤ 4 * H * R / M i := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * M i), div_le_div_iff₀ (by positivity) hM]
    have e : x ^ 2 - w ^ 2 = (x - w) * (x + w) := by ring
    have h5 : |x + w| ≤ 4 * R := by
      have : |w| ≤ |x| + |x - w| := by
        have := abs_sub_abs_le_abs_sub w x; rw [abs_sub_comm w x] at this; linarith
      have h6 := h.H_le
      have h7 := h.H_nonneg
      exact (abs_add_le x w).trans (by linarith)
    rw [e, abs_mul]
    have := mul_le_mul h2 h5 (abs_nonneg _) (by have := h.H_nonneg; positivity)
    nlinarith
  have h5 : 4 * |x| ^ 3 / M i ^ 2 ≤ 4 * R ^ 3 / M i ^ 2 := by gcongr
  have h6 : |x| / M i ≤ R / M i := by gcongr
  have e : lw (M i) (N y i) - (base (M i) - w ^ 2 / (2 * M i)) =
      (lw (M i) (N y i) - (base (M i) - x ^ 2 / (2 * M i))) - (x ^ 2 / (2 * M i) - w ^ 2 / (2 * M i)) := by ring
  rw [e]
  exact (abs_sub _ _).trans (by linarith)

/-- Lattice points in the box, from above. -/
lemma upper (h : Slice M L s z Y N S H R δ) {U U' : Set (ι → ℝ)} (hU' : MeasurableSet {u | L u ∈ U'})
    (hUU : ∀ x ∈ U, ∀ x', (∀ i, |x i - x' i| ≤ 2 * H) → x' ∈ U') :
    ∑ y ∈ Y with (∀ i, |dev M N y i| ≤ R) ∧ dev M N y ∈ U, ENNReal.ofReal (wt M N y) ≤
      ENNReal.ofReal (Real.exp (con M + δ)) * nu M L {u | L u ∈ U'} := by
  rw [← shift M L z hU', ← lintegral_const_mul (f := fun t => dens M L (t - z)) _ ((dens_meas M L).comp (measurable_id.sub_const z))]
  refine sum_le_integral _ _ _ _ (fun y hy t ht => ?_) ((measurable_id.sub_const z) hU')
  obtain ⟨hy, hR, hyU⟩ := mem_filter.1 hy
  refine ⟨hUU _ hyU _ fun i => cell_dev h hy ht i, ?_⟩
  unfold dens wt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := (abs_le.1 (weight_near h hy ht hR)).2
  linarith

/-- Lattice points in the box, from below. -/
lemma lower (h : Slice M L s z Y N S H R δ) {U U' : Set (ι → ℝ)} (hU' : MeasurableSet {u | L u ∈ U' ∧ ∀ i, |L u i| ≤ R / 2})
    (hUU : ∀ x ∈ U', ∀ x', (∀ i, |x' i - x i| ≤ 2 * H) → x' ∈ U) :
    ENNReal.ofReal (Real.exp (con M - δ)) * nu M L {u | L u ∈ U' ∧ ∀ i, |L u i| ≤ R / 2} ≤
      ∑ y ∈ Y with (∀ i, |dev M N y i| ≤ R) ∧ dev M N y ∈ U, ENNReal.ofReal (wt M N y) := by
  rw [← shift M L z hU', ← lintegral_const_mul (f := fun t => dens M L (t - z)) _ ((dens_meas M L).comp (measurable_id.sub_const z))]
  refine integral_le_sum _ _ _ _ ((measurable_id.sub_const z) hU') fun t ht => ?_
  obtain ⟨htU, htR⟩ := ht
  obtain ⟨y, hyd⟩ : ∃ y : F → ℤ, y = fun f => ⌊t f⌋ := ⟨_, rfl⟩
  have hc : t ∈ cell y := by rw [hyd]; exact fun f => rfl
  rw [← hyd]
  have R0 : 0 ≤ R := by have := h.H_nonneg; have := h.H_le; linarith
  have hy : y ∈ Y := by
    refine h.full y fun i => ?_
    have h1 : |L ((fun f => (y f : ℝ)) - t) i| ≤ H := by
      refine h.L_le _ (fun f => ?_) i
      have : ⌊t f⌋ = y f := hc f
      have h3 := Int.floor_le (t f)
      have h4 := Int.lt_floor_add_one (t f)
      rw [this] at h3 h4
      simp only [Pi.sub_apply]
      rw [abs_le]; constructor <;> linarith
    have e : (fun f => (y f : ℝ)) - z = ((fun f => (y f : ℝ)) - t) + (t - z) := by abel
    rw [e, map_add]; simp only [Pi.add_apply]
    have h2 := htR i
    have h3 := h.s_le i
    have h4 := h.R_le i
    have h5 := h.H_le
    have h6 := h.M_pos i
    rw [abs_le] at h1 h2 h3
    linarith [h1.1, h2.1, h3.1]
  have hd := fun i => cell_dev h hy hc i
  have hR : ∀ i, |dev M N y i| ≤ R := by
    intro i
    have h1 := abs_sub_abs_le_abs_sub (dev M N y i) (L (t - z) i)
    have h2 := htR i
    have h5 := h.H_le
    linarith [hd i]
  refine ⟨mem_filter.2 ⟨hy, hR, hUU _ htU _ hd⟩, ?_⟩
  unfold dens wt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := (abs_le.1 (weight_near h hy hc hR)).1
  linarith

end BallsCell
