module

public import Review.BallsCellsProof.Compare

@[expose] public section

/-! The conditional law of the counts against the normalized Gaussian law on the slice. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal MeasureTheory
open scoped Classical ENNReal

variable {ι F : Type} [Fintype ι] [Fintype F]
variable {M : ι → ℝ} {L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)} {s : ι → ℝ} {z : F → ℝ} {Y : Finset (F → ℤ)} {N : (F → ℤ) → ι → ℕ} {S H R δ : ℝ}

/-- The normalized Gaussian law. -/
def gs (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (U : Set (ι → ℝ)) : ℝ :=
  (nu M L {u | L u ∈ U}).toReal / (nu M L Set.univ).toReal

/-- The conditional probability. -/
def pc (M : ι → ℝ) (Y : Finset (F → ℤ)) (N : (F → ℤ) → ι → ℕ) (U : Set (ι → ℝ)) : ℝ :=
  (∑ y ∈ Y with dev M N y ∈ U, wt M N y) / ∑ y ∈ Y, wt M N y

lemma wt_pos (y : F → ℤ) : 0 < wt M N y := Real.exp_pos _

/-- The lattice point next to the mean. -/
lemma center (h : Slice M L s z Y N S H R δ) : ∃ y ∈ Y, Real.exp (con M - δ) ≤ wt M N y := by
  obtain ⟨y, hyd⟩ : ∃ y : F → ℤ, y = fun f => ⌊z f⌋ := ⟨_, rfl⟩
  have hc : z ∈ cell y := by rw [hyd]; exact fun f => rfl
  have hy : y ∈ Y := by
    refine h.full y fun i => ?_
    have h1 : |L ((fun f => (y f : ℝ)) - z) i| ≤ H := by
      refine h.L_le _ (fun f => ?_) i
      have : ⌊z f⌋ = y f := hc f
      have h3 := Int.floor_le (z f)
      have h4 := Int.lt_floor_add_one (z f)
      rw [this] at h3 h4
      simp only [Pi.sub_apply]
      rw [abs_le]; constructor <;> linarith
    have h3 := h.s_le i
    have h4 := h.R_le i
    have h5 := h.H_le
    have h6 := h.M_pos i
    have h7 := h.H_nonneg
    rw [abs_le] at h1 h3
    linarith [h1.1, h3.1]
  refine ⟨y, hy, ?_⟩
  have hR : ∀ i, |dev M N y i| ≤ R := by
    intro i
    have := cell_dev h hy hc i
    rw [sub_self, map_zero] at this
    simp only [Pi.zero_apply, sub_zero] at this
    have h5 := h.H_le
    have h7 := h.H_nonneg
    linarith
  have := weight_near h hy hc hR
  have q : quad M L (z - z) = 0 := by simp [quad]
  rw [q] at this
  exact Real.exp_le_exp.2 (by have := (abs_le.1 this).1; linarith)

/-- The error outside the box. -/
def tailD (M : ι → ℝ) (Y : Finset (F → ℤ)) (S R δ : ℝ) : ℝ :=
  #Y * Real.exp (δ + ∑ i, Real.log (2 * Real.pi * M i) / 2 - R ^ 2 / (4 * S))

lemma far (h : Slice M L s z Y N S H R δ) (hN : ∀ y ∈ Y, ∀ i, (N y i : ℝ) ≤ S) :
    ∑ y ∈ Y with ¬ ∀ i, |dev M N y i| ≤ R, wt M N y ≤ tailD M Y S R δ * ∑ y ∈ Y, wt M N y := by
  obtain ⟨y0, hy0, h0⟩ := center h
  have R0 : 0 ≤ R := by have := h.H_nonneg; have := h.H_le; linarith
  have h1 : ∀ y ∈ Y.filter (fun y => ¬ ∀ i, |dev M N y i| ≤ R), wt M N y ≤
      Real.exp (δ + ∑ i, Real.log (2 * Real.pi * M i) / 2 - R ^ 2 / (4 * S)) * wt M N y0 := by
    intro y hy
    obtain ⟨hy, hR⟩ := mem_filter.1 hy
    push Not at hR
    obtain ⟨i, hi⟩ := hR
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : ∀ j, lw (M j) (N y j) ≤ M j - (if j = i then R ^ 2 / (4 * S) else 0) := by
      intro j
      have h3 := lw_far (h.M_pos j) (h.M_le j) (hN y hy j)
      have hS := h.S_pos
      split_ifs with hj
      · subst hj
        have : R ^ 2 / (4 * S) ≤ ((N y j : ℝ) - M j) ^ 2 / (4 * S) := by
          have : R ^ 2 ≤ ((N y j : ℝ) - M j) ^ 2 := by
            rw [← sq_abs ((N y j : ℝ) - M j)]; exact pow_le_pow_left₀ R0 hi.le 2
          gcongr
        linarith
      · have : 0 ≤ ((N y j : ℝ) - M j) ^ 2 / (4 * S) := by positivity
        linarith
    have h3 := sum_le_sum fun j (_ : j ∈ univ) => h2 j
    rw [sum_sub_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)] at h3
    have h4 : con M = ∑ j, M j - ∑ i, Real.log (2 * Real.pi * M i) / 2 := by
      unfold con base; rw [sum_sub_distrib]
    rw [h4]; linarith
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have h5 : wt M N y0 ≤ ∑ y ∈ Y, wt M N y := single_le_sum (f := wt M N) (fun y _ => (wt_pos y).le) hy0
  have h6 : (#(Y.filter fun y => ¬ ∀ i, |dev M N y i| ≤ R) : ℝ) ≤ #Y := by exact_mod_cast card_filter_le _ _
  unfold tailD
  rw [mul_assoc]
  have := wt_pos (M := M) (N := N) y0
  gcongr

lemma sum_real (T : Finset (F → ℤ)) : ∑ y ∈ T, ENNReal.ofReal (wt M N y) = ENNReal.ofReal (∑ y ∈ T, wt M N y) :=
  (ENNReal.ofReal_sum_of_nonneg fun y _ => (wt_pos y).le).symm

theorem ratio (h : Slice M L s z Y N S H R δ) (hN : ∀ y ∈ Y, ∀ i, (N y i : ℝ) ≤ S) {φ : F → ι} (hφ : ∀ u f, L u (φ f) = u f)
    {κ : ℝ} (hκ : κ < 1) (h1 : tailD M Y S R δ ≤ κ) (h2 : Real.exp (-((R / 2) ^ 2 / (4 * S))) * 2 ^ Fintype.card F ≤ κ)
    {U V : Set (ι → ℝ)} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    ((∀ x ∈ U, ∀ x', (∀ i, |x i - x' i| ≤ 2 * H) → x' ∈ V) → pc M Y N U ≤ Real.exp (2 * δ) / (1 - κ) * gs M L V + κ) ∧
      ((∀ x ∈ V, ∀ x', (∀ i, |x' i - x i| ≤ 2 * H) → x' ∈ U) → gs M L V ≤ Real.exp (2 * δ) / (1 - κ) * pc M Y N U + κ) := by
  have hLm : Measurable fun u : F → ℝ => L u := (LinearMap.continuous_of_finiteDimensional L).measurable
  have fin := nu_finite h.M_pos h.S_pos h.M_le L hφ
  have pos := nu_pos M L
  have G0 : 0 < (nu M L Set.univ).toReal := ENNReal.toReal_pos pos fin
  have finU : ∀ W, nu M L W ≠ ∞ := fun W => ne_top_of_le_ne_top fin (lintegral_mono_set (Set.subset_univ W))
  have κ0 : 0 ≤ κ := le_trans (by positivity) h2
  have R0 : 0 ≤ R := by have := h.H_nonneg; have := h.H_le; linarith
  obtain ⟨y0, hy0, -⟩ := center h
  have T0 : 0 < ∑ y ∈ Y, wt M N y := sum_pos (fun y _ => wt_pos y) ⟨y0, hy0⟩
  have far := far h hN
  have far : ∑ y ∈ Y with ¬ ∀ i, |dev M N y i| ≤ R, wt M N y ≤ κ * ∑ y ∈ Y, wt M N y :=
    far.trans (mul_le_mul_of_nonneg_right h1 T0.le)
  have mbox : MeasurableSet {u : F → ℝ | ∀ i, |L u i| ≤ R / 2} := by
    rw [show {u : F → ℝ | ∀ i, |L u i| ≤ R / 2} = ⋂ i, {u | |L u i| ≤ R / 2} by ext; simp]
    exact MeasurableSet.iInter fun i => (isClosed_le (cont L i).abs continuous_const).measurableSet
  -- the Gaussian mass outside the box
  have gout : ∀ W : Set (ι → ℝ), (nu M L {u | L u ∈ W}).toReal ≤
      (nu M L {u | L u ∈ W ∧ ∀ i, |L u i| ≤ R / 2}).toReal + κ * (nu M L Set.univ).toReal := by
    intro W
    have a1 : nu M L {u | L u ∈ W} ≤ nu M L {u | L u ∈ W ∧ ∀ i, |L u i| ≤ R / 2} + nu M L {u | ∃ i, R / 2 < |L u i|} := by
      unfold nu
      refine (lintegral_mono_set (fun u hu => ?_)).trans (lintegral_union_le _ _ _)
      by_cases hb : ∀ i, |L u i| ≤ R / 2
      · exact Or.inl ⟨hu, hb⟩
      · push Not at hb; exact Or.inr hb
    have a2 := nu_out h.M_pos h.M_le L (r := R / 2) (by linarith)
    have a3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨finU _, finU _⟩) a1
    rw [ENNReal.toReal_add (finU _) (finU _)] at a3
    have a4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) a2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at a4
    have a5 := mul_le_mul_of_nonneg_right h2 G0.le
    linarith
  -- the comparisons in real numbers
  have up : ∀ {U U' : Set (ι → ℝ)}, MeasurableSet U' → (∀ x ∈ U, ∀ x', (∀ i, |x i - x' i| ≤ 2 * H) → x' ∈ U') →
      ∑ y ∈ Y with dev M N y ∈ U, wt M N y ≤ Real.exp (con M + δ) * (nu M L {u | L u ∈ U'}).toReal + κ * ∑ y ∈ Y, wt M N y := by
    intro U U' hU' hUU
    have b1 := upper h (hLm hU') hUU
    rw [sum_real] at b1
    have b2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finU _)) b1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (sum_nonneg fun y _ => (wt_pos y).le)] at b2
    have b3 : ∑ y ∈ Y with dev M N y ∈ U, wt M N y ≤ (∑ y ∈ Y with (∀ i, |dev M N y i| ≤ R) ∧ dev M N y ∈ U, wt M N y) +
        ∑ y ∈ Y with ¬ ∀ i, |dev M N y i| ≤ R, wt M N y := by
      rw [← sum_union (disjoint_filter.2 fun y _ h1 h2 => h2 h1.1)]
      refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => (wt_pos y).le
      have hy := mem_filter.1 hy
      by_cases hb : ∀ i, |dev M N y i| ≤ R
      · exact mem_union_left _ (mem_filter.2 ⟨hy.1, hb, hy.2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hy.1, hb⟩)
    linarith
  have low : ∀ {U U' : Set (ι → ℝ)}, MeasurableSet U' → (∀ x ∈ U', ∀ x', (∀ i, |x' i - x i| ≤ 2 * H) → x' ∈ U) →
      Real.exp (con M - δ) * ((nu M L {u | L u ∈ U'}).toReal - κ * (nu M L Set.univ).toReal) ≤ ∑ y ∈ Y with dev M N y ∈ U, wt M N y := by
    intro U U' hU' hUU
    have b1 := lower h ((hLm hU').inter mbox) hUU
    rw [sum_real] at b1
    have b2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top b1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (sum_nonneg fun y _ => (wt_pos y).le)] at b2
    have b3 : ∑ y ∈ Y with (∀ i, |dev M N y i| ≤ R) ∧ dev M N y ∈ U, wt M N y ≤ ∑ y ∈ Y with dev M N y ∈ U, wt M N y :=
      sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.2⟩) fun y _ _ => (wt_pos y).le
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (b2.trans b3)
    have := gout U'
    linarith
  have allU := up (U := Set.univ) (U' := Set.univ) MeasurableSet.univ (fun _ _ _ _ => trivial)
  have allL := low (U := Set.univ) (U' := Set.univ) MeasurableSet.univ (fun _ _ _ _ => trivial)
  simp only [Set.mem_univ, Set.ofPred_true, filter_true] at allU allL
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ y ∈ Y, wt M N y := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (nu M L Set.univ).toReal := ⟨_, rfl⟩
  have e1 : Real.exp (con M + δ) = Real.exp (con M) * Real.exp δ := Real.exp_add _ _
  have e2 : Real.exp (con M - δ) = Real.exp (con M) / Real.exp δ := Real.exp_sub _ _
  have e3 : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (con M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp δ := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ Real.exp_pos _
  have E0 : 0 < E := hE ▸ Real.exp_pos _
  unfold pc gs
  constructor
  · intro hUU
    have a := up hV hUU
    rw [e1, ← hc, ← hE, ← hT] at a
    rw [e2, ← hc, ← hE, ← hT, ← hG] at allL
    rw [← hT, ← hG, e3, ← hE, div_le_iff₀ (hT ▸ T0)]
    obtain ⟨g, hg⟩ : ∃ g, g = (nu M L {u | L u ∈ V}).toReal := ⟨_, rfl⟩
    have g0 : 0 ≤ g := hg ▸ ENNReal.toReal_nonneg
    rw [← hg] at a ⊢
    have G0' : 0 < G := hG ▸ G0
    have b : c * G ≤ E / (1 - κ) * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ E0] at allL
      nlinarith
    have d : c * E * g ≤ E * E / (1 - κ) * (g / G) * T := by
      have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ E * (g / G))
      calc c * E * g = E * (g / G) * (c * G) := by field_simp
        _ ≤ _ := this
        _ = _ := by ring
    linarith
  · intro hUU
    have a := low hV hUU
    rw [e2, ← hc, ← hE, ← hG] at a
    rw [e1, ← hc, ← hE, ← hT, ← hG] at allU
    rw [← hT, ← hG, e3, ← hE, div_le_iff₀ (hG ▸ G0)]
    obtain ⟨g, hg⟩ : ∃ g, g = (nu M L {u | L u ∈ V}).toReal := ⟨_, rfl⟩
    rw [← hg] at a ⊢
    obtain ⟨p, hp⟩ : ∃ p, p = ∑ y ∈ Y with dev M N y ∈ U, wt M N y := ⟨_, rfl⟩
    have p0 : 0 ≤ p := hp ▸ sum_nonneg fun y _ => (wt_pos y).le
    rw [← hp] at a ⊢
    have T0' : 0 < T := hT ▸ T0
    have b : T ≤ c * E * G / (1 - κ) := by rw [le_div_iff₀ (by linarith)]; linarith
    have d : g - κ * G ≤ E * p / c := by
      rw [le_div_iff₀ c0]; rw [div_mul_eq_mul_div, div_le_iff₀ E0] at a; linarith
    have f : E * p / c ≤ E * E / (1 - κ) * (p / T) * G := by
      have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ E * p / (c * T))
      calc E * p / c = E * p / (c * T) * T := by field_simp
        _ ≤ _ := this
        _ = _ := by field_simp
    linarith

end BallsCell
