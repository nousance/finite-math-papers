module

public import Review.BallsNormalProof.Clt

@[expose] public section

/-! # Upper and lower sums -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open scoped Classical ENNReal

variable {S : Type} [Fintype S]

/-- The change of a coordinate inside a unit cell, without the factor 1/sqrt k. -/
def step (s : ℕ) (η : ℝ) : ℝ := 2 ^ s * ((s + 1) * 2 ^ s) * (1 / η) ^ s

lemma cell_close {η p : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (k : ℕ) (w : S → ℕ)
    {v : Free S → ℤ} {t : Free S → ℝ} (ht : t ∈ cell v) (A : Free S) :
    |cv p k w (fun A => (v A : ℝ)) A - cv p k w t A| ≤ step (Fintype.card S) η / Real.sqrt k := by
  rw [cv_lin p k w t, cv_lin p k w (fun A => (v A : ℝ))]
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  rw [← Pi.sub_apply, ← map_sub]
  refine lin_bound η0 p0 p1 k (fun A => ?_) A
  have h := ht A
  have h1 := Int.floor_le (t A)
  have h2 := Int.lt_floor_add_one (t A)
  rw [h] at h1 h2
  simp only [Pi.sub_apply]
  rw [abs_le]; constructor <;> linarith

lemma bell_nonneg {F : Type} [Fintype F] (x : F → ℝ) : 0 ≤ bell x := (Real.exp_pos _).le

theorem sandwich (s : ℕ) {η m ε : ℝ} (η0 : 0 < η) (m0 : 0 ≤ m) (hε : 0 < ε) : ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ (S : Type) [Fintype S], Fintype.card S = s → ∀ (K : Type) [Fintype K], k₀ ≤ Fintype.card K → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ w : S → ℕ, (∀ i, |(w i : ℝ) - Fintype.card K * p| ≤ m) → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ U : Set (Free S → ℝ), MeasurableSet U →
          (#{f ∈ linesF K w | (∀ A, |vec p f A| ≤ rad (Fintype.card K)) ∧ vec p f ∈ U} : ℝ) ≤
            ρ * (Real.exp ε * (gauss (Free S)).real
              (Metric.thickening (2 * step (Fintype.card S) η / Real.sqrt (Fintype.card K)) U)) ∧
          ρ * (gauss (Free S)).real (U ∩ {x | ∀ A, |x A| ≤ rad (Fintype.card K) / 2}) ≤
            Real.exp ε * #{f ∈ linesF K w | vec p f ∈
              Metric.thickening (2 * step (Fintype.card S) η / Real.sqrt (Fintype.card K)) U} := by
  set C := step s η with hC
  have C0 : 0 < C := by rw [hC]; unfold step; positivity
  obtain ⟨k₁, hloc⟩ := local_cells s η0 m0 (show 0 < ε / 2 by positivity)
  set c : ℝ := 2 ^ s * (1 / η) ^ s with hc
  have c0 : 0 < c := by positivity
  obtain ⟨k₂, k21, hR⟩ := rad_large (max (max 1 (2 / η * m)) (max (4 * C) (max c (4 * 2 ^ s * C / ε))))
  refine ⟨max k₁ k₂, k21.trans (le_max_right _ _), fun S _ hs K _ hK p p0 p1 w hw => ?_⟩
  subst hs
  set k := Fintype.card K with hk
  have kk : 1 ≤ k := k21.trans (le_of_max_le_right hK)
  have k0 : (0 : ℝ) < k := by exact_mod_cast kk
  have hRk := hR k (le_of_max_le_right hK)
  set R := rad k with hRd
  have R1 : 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hRk
  have Rm : 2 / η * m ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hRk
  have RC : 4 * C ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRk
  have Rc : c ≤ R := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hRk
  have Rε : 4 * 2 ^ Fintype.card S * C / ε ≤ R := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hRk
  have R0 : 0 < R := by linarith
  obtain ⟨R4, R8⟩ := rad_pow k
  rw [← hRd] at R4 R8
  have r0 : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
  have pp : 0 < p := by linarith
  have pp1 : p < 1 := by linarith
  obtain ⟨K0, hK0⟩ := hloc S rfl k (le_of_max_le_left hK) p p0 p1 (fun i => (w i : ℝ)) hw
  obtain ⟨J, J0, J1, hJ⟩ := gauss_affine (lin (S := S) p k) (lin_det pp pp1 (by omega)) (cv p k w 0)
  simp only [← cv_lin] at hJ
  set G := Real.exp (Real.log k.factorial - K0) with hG
  have G0 : 0 < G := Real.exp_pos _
  have Jr : 0 < J.toReal := ENNReal.toReal_pos J0 J1
  set δ := C / Real.sqrt k with hδ
  have δ0 : 0 < δ := by positivity
  have δR : δ * R ^ 3 ≤ C := by
    rw [hδ, ← R4, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ R1 (by norm_num)
    gcongr
  have δ1 : δ ≤ R / 4 := by
    have : δ ≤ C := by
      refine le_trans ?_ δR
      exact le_mul_of_one_le_right δ0.le (one_le_pow₀ R1)
    linarith
  have cF : (Fintype.card (Free S) : ℝ) ≤ 2 ^ Fintype.card S := by
    have := Fintype.card_subtype_le (fun A : Finset S => 2 ≤ #A)
    rw [Fintype.card_finset] at this; exact_mod_cast this
  have δε : Fintype.card (Free S) * (δ * (2 * (2 * R))) ≤ 2 * (ε / 2) := by
    have h1 : δ * R * R ≤ C := by
      refine le_trans ?_ δR
      have : R * R ≤ R ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ R1 (by norm_num)
      calc δ * R * R = δ * (R * R) := by ring
        _ ≤ _ := by gcongr
    have h2 : 4 * 2 ^ Fintype.card S * C ≤ R * ε := by rwa [div_le_iff₀ hε] at Rε
    have h3 : 4 * 2 ^ Fintype.card S * (δ * R) * R ≤ ε * R := by nlinarith [show (0 : ℝ) ≤ 4 * 2 ^ Fintype.card S by positivity]
    have h4 : 4 * 2 ^ Fintype.card S * (δ * R) ≤ ε := le_of_mul_le_mul_right h3 R0
    calc _ ≤ 2 ^ Fintype.card S * (δ * (2 * (2 * R))) := by gcongr
      _ = 4 * 2 ^ Fintype.card S * (δ * R) := by ring
      _ ≤ _ := by linarith
  -- number of fillings with the counts of f
  have num : ∀ f ∈ linesF K w, (∀ A, |vec p f A| ≤ R) →
      (#{g : K → Finset S | times g = times f} : ℝ) ≤ G * Real.exp (ε / 2) * bell (vec p f) ∧
      G * bell (vec p f) ≤ Real.exp (ε / 2) * #{g : K → Finset S | times g = times f} := by
    intro f hf hfR
    have h := hK0 (times f) (fun A => ((free f A : ℤ) : ℝ)) (fun x => (congrFun (full_times hf) x).symm)
      (fun A => by have := congrFun (cv_free (p := p) hf) A; simp only [cv] at this; rw [this]; exact hfR A)
    have e : ∀ A : Free S, cc p k (fun i => (w i : ℝ)) (fun A => ((free f A : ℤ) : ℝ)) A = vec p f A :=
      fun A => congrFun (cv_free (p := p) hf) A
    simp only [e] at h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [count_real, ← hk]
    unfold bell
    constructor
    · rw [hG, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith
    · rw [hG, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith
  -- the points of a cell
  have near : ∀ (v : Free S → ℤ) (t : Free S → ℝ), t ∈ cell v →
      ∀ A, |cv p k w (fun A => (v A : ℝ)) A - cv p k w t A| ≤ δ := fun v t ht A => cell_close η0 p0 p1 k w ht A
  have thick : ∀ (U : Set (Free S → ℝ)) (x y : Free S → ℝ), y ∈ U → (∀ A, |x A - y A| ≤ δ) →
      x ∈ Metric.thickening (2 * C / Real.sqrt k) U := by
    intro U x y hy h
    refine Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩
    have e : 2 * C / Real.sqrt k = 2 * δ := by rw [hδ]; ring
    rw [e]
    refine lt_of_le_of_lt ((dist_pi_le_iff δ0.le).2 fun A => ?_) (by linarith : δ < 2 * δ)
    rw [Real.dist_eq]; exact h A
  have cvm : Measurable (cv p k w) := by
    have : cv p k w = fun t => lin p k t + cv p k w 0 := funext fun t => cv_lin p k w t
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional (lin p k)).measurable.add_const _
  refine ⟨G * J.toReal, mul_pos G0 Jr, fun U hU => ⟨?_, ?_⟩⟩
  · -- upper bound
    set L := {f ∈ linesF K w | (∀ A, |vec p f A| ≤ R) ∧ vec p f ∈ U} with hL
    set W := Metric.thickening (2 * C / Real.sqrt k) U with hW
    have mW : MeasurableSet W := Metric.isOpen_thickening.measurableSet
    have hLm : ∀ f ∈ L, f ∈ linesF K w ∧ (∀ A, |vec p f A| ≤ R) ∧ vec p f ∈ U := fun f hf =>
      ⟨(mem_filter.1 hf).1, (mem_filter.1 hf).2⟩
    have h1 : (#L : ℝ) ≤ G * Real.exp (ε / 2) * ∑ v ∈ L.image free, bell (cv p k w fun A => (v A : ℝ)) := by
      rw [card_eq_sum_card_image free L, mul_sum]
      push_cast
      refine sum_le_sum fun v hv => ?_
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hv
      obtain ⟨f1, f2, f3⟩ := hLm f hf
      rw [cv_free f1]
      refine le_trans ?_ (num f f1 f2).1
      refine Nat.cast_le.2 (card_le_card fun g hg => ?_)
      obtain ⟨g1, g2⟩ := mem_filter.1 hg
      exact mem_filter.2 ⟨mem_univ _, times_inj (hLm g g1).1 f1 g2⟩
    have h2 : ∑ v ∈ L.image free, ENNReal.ofReal (bell (cv p k w fun A => (v A : ℝ))) ≤
        ∫⁻ t in {t | cv p k w t ∈ W}, ENNReal.ofReal (Real.exp (ε / 2)) * ENNReal.ofReal (bell (cv p k w t)) := by
      refine sum_le_integral _ _ _ _ (fun v hv t ht => ?_) (cvm mW)
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hv
      obtain ⟨f1, f2, f3⟩ := hLm f hf
      have n := near _ t ht
      rw [cv_free f1] at n ⊢
      refine ⟨thick U _ _ f3 fun A => by rw [abs_sub_comm]; exact n A, ?_⟩
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (bell_close n (R := 2 * R) (fun A => (f2 A).trans (by linarith)) (fun A => ?_) δε)
      have a1 := abs_le.1 (n A)
      have a2 := abs_le.1 (f2 A)
      rw [abs_le]; constructor <;> linarith
    rw [lintegral_const_mul _ (show Measurable (fun t => ENNReal.ofReal (bell (cv p k w t))) from bell_meas.comp cvm),
      hJ W mW] at h2
    have h3 : ∑ v ∈ L.image free, bell (cv p k w fun A => (v A : ℝ)) ≤
        Real.exp (ε / 2) * (J.toReal * (gauss (Free S)).real W) := by
      have bp : ∀ v : Free S → ℤ, 0 ≤ bell (cv p k w fun A => (v A : ℝ)) := fun v => (Real.exp_pos _).le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => bp v)] at h2
      have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top J1 (measure_ne_top _ _))) h2
      rw [ENNReal.toReal_ofReal (sum_nonneg fun v _ => bell_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h4
      exact h4
    calc (#L : ℝ) ≤ G * Real.exp (ε / 2) * (Real.exp (ε / 2) * (J.toReal * (gauss (Free S)).real W)) :=
          h1.trans (by gcongr)
      _ = G * J.toReal * ((Real.exp (ε / 2) * Real.exp (ε / 2)) * (gauss (Free S)).real W) := by ring
      _ = _ := by rw [← Real.exp_add, add_halves]
  · -- lower bound
    set W := Metric.thickening (2 * C / Real.sqrt k) U with hW
    set B := U ∩ {x : Free S → ℝ | ∀ A, |x A| ≤ R / 2} with hB
    have mB : MeasurableSet B := by
      refine hU.inter ?_
      have : {x : Free S → ℝ | ∀ A, |x A| ≤ R / 2} = ⋂ A, {x | |x A| ≤ R / 2} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun A => (isClosed_le (continuous_abs.comp (continuous_apply A)) continuous_const).measurableSet
    set L := {f ∈ linesF K w | (∀ A, |vec p f A| ≤ R) ∧ vec p f ∈ W} with hL
    have hLm : ∀ f ∈ L, f ∈ linesF K w ∧ (∀ A, |vec p f A| ≤ R) ∧ vec p f ∈ W := fun f hf =>
      ⟨(mem_filter.1 hf).1, (mem_filter.1 hf).2⟩
    have h2 : ∫⁻ t in {t | cv p k w t ∈ B}, ENNReal.ofReal (bell (cv p k w t)) ≤
        ∑ v ∈ L.image free, ENNReal.ofReal (Real.exp (ε / 2) * bell (cv p k w fun A => (v A : ℝ))) := by
      refine integral_le_sum _ (fun v => ENNReal.ofReal (Real.exp (ε / 2) * bell (cv p k w fun A => (v A : ℝ)))) _ _
        (cvm mB) fun t ht => ?_
      set v : Free S → ℤ := fun A => ⌊t A⌋ with hv
      have n := near v t (fun A => rfl)
      obtain ⟨t1, t2⟩ := ht
      have t2 : ∀ A, |cv p k w t A| ≤ R / 2 := t2
      have vR : ∀ A, |cv p k w (fun A => (v A : ℝ)) A| ≤ R := by
        intro A
        have a1 := abs_le.1 (n A)
        have a2 := abs_le.1 (t2 A)
        rw [abs_le]; constructor <;> linarith
      constructor
      · obtain ⟨f, f1, f2⟩ := exists_fill (K := K) (w := w) v (by
          intro x
          have h := cells_near η0 p0 p1 kk hw (t := fun A => (v A : ℝ)) (ρ := R) R0.le (by
            rw [← R4, div_le_iff₀ (by positivity)]
            calc _ ≤ R * 1 := by linarith
              _ ≤ R * R ^ 4 := by gcongr; exact one_le_pow₀ R1) vR x
          have h1 := (abs_le.1 h).1
          have l0 := lam_pos pp pp1 x
          have : lam p x * Real.sqrt k * (2 ^ Fintype.card S * (R * (1 / η) ^ Fintype.card S)) ≤ k * lam p x := by
            rw [← R4, ← R8]
            have : c * R ≤ R ^ 4 := by
              calc c * R ≤ R * R := by gcongr
                _ = R ^ 2 := (sq R).symm
                _ ≤ R ^ 4 := pow_le_pow_right₀ R1 (by norm_num)
            calc _ = lam p x * R ^ 4 * (c * R) := by rw [hc]; ring
              _ ≤ lam p x * R ^ 4 * R ^ 4 := by gcongr
              _ = _ := by ring
          rw [← hk]; linarith)
        have cf := cv_free (p := p) f1
        rw [f2] at cf
        refine mem_image.2 ⟨f, mem_filter.2 ⟨f1, fun A => ?_, ?_⟩, f2⟩
        · rw [← cf]; exact vR A
        · rw [← cf]; exact thick U _ _ t1 n
      · refine ENNReal.ofReal_le_ofReal (bell_close (δ := δ) (fun A => ?_) (R := 2 * R)
          (fun A => (t2 A).trans (by linarith)) (fun A => (vR A).trans (by linarith)) δε)
        rw [abs_sub_comm]; exact n A
    have bp : ∀ v : Free S → ℤ, 0 ≤ Real.exp (ε / 2) * bell (cv p k w fun A => (v A : ℝ)) :=
      fun v => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    rw [hJ B mB, ← ENNReal.ofReal_sum_of_nonneg (fun v _ => bp v), ← mul_sum] at h2
    have h3 : J.toReal * (gauss (Free S)).real B ≤
        Real.exp (ε / 2) * ∑ v ∈ L.image free, bell (cv p k w fun A => (v A : ℝ)) := by
      have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun v _ => bell_nonneg _)),
        ENNReal.toReal_mul] at h4
      exact h4
    have h1 : G * ∑ v ∈ L.image free, bell (cv p k w fun A => (v A : ℝ)) ≤
        Real.exp (ε / 2) * #{f ∈ linesF K w | vec p f ∈ W} := by
      have e : #{f ∈ linesF K w | vec p f ∈ W ∧ free f ∈ L.image free} ≤ #{f ∈ linesF K w | vec p f ∈ W} :=
        card_le_card fun f hf => by
          obtain ⟨a, b, _⟩ := mem_filter.1 hf; exact mem_filter.2 ⟨a, b⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 e) (Real.exp_pos _).le)
      rw [card_eq_sum_card_fiberwise (f := free) (t := L.image free)
        (fun f hf => mem_coe.2 (mem_filter.1 (mem_coe.1 hf)).2.2), mul_sum]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hv
      obtain ⟨f1, f2, f3⟩ := hLm f hf
      rw [cv_free f1]
      refine (num f f1 f2).2.trans ?_
      gcongr
      intro g hg
      have hg : times g = times f := (mem_filter.1 hg).2
      have g0 : free g = free f := by funext A; simp only [free, hg]
      have g1 : g ∈ linesF K w := by
        refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
        have a1 := lines_times g i
        have a2 := lines_times f i
        rw [hg, ← a2, (mem_filter.1 f1).2 i] at a1
        exact_mod_cast a1
      have g2 : vec p g = vec p f := by rw [← cv_free g1, ← cv_free f1, g0]
      exact mem_filter.2 ⟨mem_filter.2 ⟨g1, by rw [g2]; exact f3, by rw [g0]; exact hv⟩, g0⟩
    calc G * J.toReal * (gauss (Free S)).real B = G * (J.toReal * (gauss (Free S)).real B) := by ring
      _ ≤ G * (Real.exp (ε / 2) * ∑ v ∈ L.image free, bell (cv p k w fun A => (v A : ℝ))) := by gcongr
      _ = Real.exp (ε / 2) * (G * ∑ v ∈ L.image free, bell (cv p k w fun A => (v A : ℝ))) := by ring
      _ ≤ Real.exp (ε / 2) * (Real.exp (ε / 2) * #{f ∈ linesF K w | vec p f ∈ W}) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_halves]

end BallsNormal
