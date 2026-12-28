module

public import Review.LostStableProof.PartTwo

@[expose] public section

/-!
# Stability for a mixture with at most h types against any mixture: the estimate
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostTypes
open LostStable

theorem list_split {X : Type*} (p : X → Prop) [DecidablePred p] (f : X → ℝ) (L : List X) :
    ((L.filter (p ·)).map f).prod * ((L.filter (¬ p ·)).map f).prod = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a
    · simp only [h, List.filter_cons, decide_true, ite_true, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false, List.map_cons, List.prod_cons]
      rw [← ih]; ring
    · simp only [h, List.filter_cons, decide_true, ite_true, not_false_eq_true, decide_false,
        Bool.false_eq_true, ite_false, List.map_cons, List.prod_cons]
      rw [← ih]; ring

theorem list_mono {X : Type*} {f f' : X → ℝ} {L : List X} (h0 : ∀ a ∈ L, 0 ≤ f a)
    (h : ∀ a ∈ L, f a ≤ f' a) : 0 ≤ (L.map f).prod ∧ (L.map f).prod ≤ (L.map f').prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h0 a List.mem_cons_self
    have hb := h a List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg ha h1, mul_le_mul hb h2 h1 (ha.trans hb)⟩

theorem list_scale {X : Type*} (r : ℝ) (f : X → ℝ) (L : List X) :
    (L.map fun a => r * f a).prod = r^L.length * (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons]; ring

theorem collect (x y t s c e q : ℝ) :
    x*t/s*(c*e) + y*t/s*(q*(c*e)) = (x + y*q)*c*t/s*e := by ring

variable {ι : Type*} [Fintype ι] {κ : Type*} {c : ι → κ}

theorem stable_any_pos (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (μ ν : Measure (Types (LostLabels.renamings c))) (ε : ℝ), 0 < ε →
      LostLabels.largest c * (2*h) ≤ n → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      LostPrinciple.atMost h μ → variation _ n μ ν ≤ ε →
      wasserstein _ μ ν ≤ ENNReal.ofReal (C * ε^(1/((LostLabels.largest c * (2*h) : ℕ):ℝ))) := by
  obtain ⟨C₀, C0, hC⟩ := words_bound c (2*h)
  set b := LostLabels.largest c with hbdef
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  let Cq : ℝ := (Fintype.card (ι × Fin b) * 4)^h
  have Cq0 : 0 ≤ Cq := by positivity
  let D : ℝ := (5^(2*h) + 6^(2*h) * Cq) * C₀ * ((4*b)^b)^(2*h)
  have D0 : 0 ≤ D := by positivity
  refine ⟨K h * (1 + D) + 4*b*(1 + Cq*C₀), add_nonneg (mul_nonneg (K_nonneg _) (by positivity))
    (by positivity), fun n μ ν ε εp hn pμ pν aμ hε => ?_⟩
  set L := b*(2*h) with hL
  have L0 : 0 < L := Nat.mul_pos hb (by omega)
  obtain ⟨l, hl⟩ : ∃ l, L = l+1 := ⟨L-1, by omega⟩
  set θ := ε^(1/(L:ℝ)) with hθ
  have θ0 : 0 < θ := Real.rpow_pos_of_pos εp _
  have θL : θ^L = ε := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul εp.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have sing := singletons (block_separates (c := c) hb)
  obtain ⟨S, cS, hμ⟩ := aμ
  have Sne : S.Nonempty := by
    by_contra k
    rw [Finset.not_nonempty_iff_eq_empty] at k
    subst k
    have : ∀ᵐ x ∂μ, False := hμ.mono fun x hx => by simp at hx
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at this
    exact IsProbabilityMeasure.ne_zero μ this
  -- the atoms, listed h times in all
  obtain ⟨x₀, hx₀⟩ := Sne
  let A₀ : List (Types (LostLabels.renamings c)) := S.toList ++ List.replicate (h - S.card) x₀
  have lA : A₀.length = h := by simp [A₀]; omega
  have mA (x) : x ∈ A₀ ↔ x ∈ S := by
    simp only [A₀, List.mem_append, Finset.mem_toList, List.mem_replicate]
    exact ⟨fun h => h.elim id fun h => h.2 ▸ hx₀, .inl⟩
  let Q := squares (coordinate c) A₀
  have Q0 (y) : 0 ≤ Q y := squares_nonneg A₀ y
  have tot (ρ : Measure (Types (LostLabels.renamings c))) [IsProbabilityMeasure ρ]
      (hρ : ∀ᵐ x ∂ρ, x ∈ S) : ∑ x ∈ S, ρ.real {x} = 1 := by
    have := LostPrinciple.integral_atoms hρ 1
    simpa using this.symm
  have words : ∀ w : List (ι × Fin b), w.length ≤ 2*h →
      |difference μ ν (w.map (coordinate c)).prod| ≤ C₀ * ε := fun w hw =>
    (hC n μ ν pμ pν hn w hw).trans (mul_le_mul_of_nonneg_left hε C0)
  have IQ : ∫ y, Q y ∂ν ≤ Cq * (C₀*ε) := by
    have h1 := squares_tame (e := coordinate c) coordinate_box A₀
    rw [lA] at h1
    have h2 := h1 (difference μ ν) (C₀*ε) words
    have h3 : ∫ y, Q y ∂μ = 0 := by
      rw [LostPrinciple.integral_atoms hμ]
      exact Finset.sum_eq_zero fun x hx => by
        rw [show Q x = 0 from squares_zero ((mA x).mpr hx), mul_zero]
    have h4 : difference μ ν Q = - ∫ y, Q y ∂ν := by
      change ∫ y, Q y ∂μ - ∫ y, Q y ∂ν = _
      rw [h3, zero_sub]
    change |difference μ ν Q| ≤ _ at h2
    rw [h4, abs_neg] at h2
    exact (le_abs_self _).trans h2
  obtain ⟨near, near_mem, near_le, meas⟩ := exists_nearest (e := coordinate c) (S := S) ⟨x₀, hx₀⟩
  -- distance to the nearest atom
  let R : C(Types (LostLabels.renamings c), ℝ) := (4*b:ℝ) • (θ • 1 + (θ^l)⁻¹ • Q)
  have Rv (y) : R y = 4*b*(θ + Q y/θ^l) := by
    simp only [R, smul_apply, add_apply, one_apply, smul_eq_mul]
    ring
  have hR (y) : typeDist _ (near y) y ≤ R y := by
    rw [Rv]
    refine (far_bound hb (near y) y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [far_comm]
    set f := far (coordinate c) y (near y)
    have f0 : 0 ≤ f := far_nonneg _ _
    set X := f^(1/(b:ℝ)) with hX
    have X0 : 0 ≤ X := Real.rpow_nonneg f0 _
    have Xb : X^b = f := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul f0, one_div_mul_cancel (by positivity),
        Real.rpow_one]
    have XL : X^L ≤ Q y := by
      rw [hL, pow_mul, Xb, mul_comm 2 h, pow_mul]
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (double_far_le A₀ y)
      have := (list_mono (L := A₀) (f := fun _ => f) (f' := fun a => far (coordinate c) y a)
        (fun _ _ => f0) fun a ha => near_le y a ((mA a).mp ha)).2
      simpa [lA] using this
    by_cases le : X ≤ θ
    · exact le.trans (le_add_of_nonneg_right (div_nonneg (Q0 y) (by positivity)))
    · push Not at le
      have : X ≤ Q y/θ^l := by
        rw [le_div_iff₀ (by positivity)]
        calc X * θ^l ≤ X * X^l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ θ0.le le.le l) X0
          _ = X^L := by rw [hl]; ring
          _ ≤ Q y := XL
      linarith
  have IR : ∫ y, R y ∂ν ≤ 4*b*(1 + Cq*C₀) * θ := by
    simp only [Rv]
    rw [integral_const_mul, integral_add (integrable_const _)
      ((LostPrinciple.integrable Q ν).div_const _), integral_div, integral_const]
    simp only [probReal_univ, one_smul]
    have : (∫ y, Q y ∂ν)/θ^l ≤ Cq*C₀*θ := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ Cq*(C₀*ε) := IQ
        _ = _ := by rw [← θL, hl]; ring
    calc _ ≤ 4*b*(θ + Cq*C₀*θ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  -- masses near the atoms
  have cellsum (A : Finset (Types (LostLabels.renamings c))) :
      ∑ a ∈ A, ν.real (near ⁻¹' {a}) = ν.real (near ⁻¹' A) := by
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext y
      simp
    · intro a _ a' _ h
      refine Set.disjoint_left.mpr fun y hy hy' => h ?_
      exact (hy : near y = a).symm.trans hy'
    · exact fun a _ => meas _
  have M0 : 0 ≤ (1 + D) * θ := by positivity
  have totν : ∑ x ∈ S, ν.real (near ⁻¹' {x}) = 1 := by
    rw [cellsum]
    have : near ⁻¹' (S : Set (Types (LostLabels.renamings c))) = Set.univ := by
      ext y; simpa using near_mem y
    rw [this, probReal_univ]
  have bal : Balanced (typeDist (LostLabels.renamings c)) S (fun x => μ.real {x})
      (fun x => ν.real (near ⁻¹' {x})) ((1 + D) * θ) := by
    intro A hA Ane Bne s s0 cross
    have w1 : |∑ a ∈ A, (μ.real {a} - ν.real (near ⁻¹' {a}))| ≤ 1 := by
      rw [Finset.sum_sub_distrib, cellsum, abs_le]
      have h1 : 0 ≤ ∑ a ∈ A, μ.real {a} := Finset.sum_nonneg fun _ _ => measureReal_nonneg
      have h2 : ∑ a ∈ A, μ.real {a} ≤ 1 := by
        rw [← tot μ hμ]
        exact Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => measureReal_nonneg
      have h3 : 0 ≤ ν.real (near ⁻¹' A) := measureReal_nonneg
      have h4 : ν.real (near ⁻¹' A) ≤ 1 := measureReal_le_one
      constructor <;> linarith
    rcases le_or_gt s θ with le | lt
    · calc _ ≤ θ * 1 := mul_le_mul le w1 (abs_nonneg _) θ0.le
        _ ≤ _ := by nlinarith [mul_nonneg D0 θ0.le]
    have sp : 0 < s := θ0.trans lt
    have s1 : s ≤ 1 := by
      obtain ⟨a, ha⟩ := Ane
      obtain ⟨x, hx⟩ := Bne
      exact (cross a ha x hx).trans (typeDist_le_one _ _)
    obtain ⟨g1, sep⟩ := cut_exact hb sp s1 cross
    set g := (s/(4*b))^b with hg
    have g0 : 0 < g := by positivity
    let LL := A₀ ++ A₀
    let LA := LL.filter (· ∈ A)
    let LB := LL.filter (¬ · ∈ A)
    have mLL (x) : x ∈ LL ↔ x ∈ S := by simp [LL, mA]
    have mLA (x) : x ∈ LA ↔ x ∈ A := by
      simp only [LA, List.mem_filter, mLL, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
    have mLB (x) : x ∈ LB ↔ x ∈ S \ A := by
      simp only [LB, List.mem_filter, mLL, decide_eq_true_eq, Finset.mem_sdiff]
    have len : LA.length + LB.length = 2*h := by
      have h1 := list_split (· ∈ A) (fun _ => (2:ℝ)) LL
      simp only [List.map_const', List.prod_replicate, ← pow_add] at h1
      have h2 := pow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num) h1
      have h3 : LL.length = 2*h := by simp [LL, lA]; ring
      exact h2.trans h3
    obtain ⟨P, tP, vP⟩ := cut g0 g1 coordinate_box _ LA LB len
      fun a ha x hx => sep a ((mLA a).mp ha) x ((mLB x).mp hx)
    have ρ0 (y a) : 0 ≤ far (coordinate c) y a / g := div_nonneg (far_nonneg _ _) g0.le
    -- far from the cut the polynomial is close to the indicator
    let E : ℝ := 6^(2*h)/g^(2*h)
    have prodQ (y) : 2^(2*h) * (LL.map fun a => 3 * (far (coordinate c) y a / g)).prod ≤ E * Q y := by
      have h1 : (LL.map fun a => 3 * (far (coordinate c) y a / g)).prod =
          (3/g)^(2*h) * (A₀.map fun a => far (coordinate c) y a).prod^2 := by
        have : (fun a => 3 * (far (coordinate c) y a / g)) = fun a => (3/g) * far (coordinate c) y a := by
          funext a; ring
        rw [this, list_scale, show LL.length = 2*h by simp [LL, lA]; ring, List.map_append,
          List.prod_append, sq]
      rw [h1]
      have h2 := double_far_le (e := coordinate c) A₀ y
      calc _ = E * (A₀.map fun a => far (coordinate c) y a).prod^2 := by
            simp only [E]
            rw [div_pow, show (6:ℝ) = 2*3 by norm_num, mul_pow]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have triple {y x z : Types (LostLabels.renamings c)} (h1 : far (coordinate c) y z ≤ far (coordinate c) y x)
        (h2 : g ≤ far (coordinate c) z x) :
        1 + far (coordinate c) y x / g ≤ 3 * (far (coordinate c) y x / g) := by
      have h3 := far_triangle (e := coordinate c) z y x
      rw [far_comm z y] at h3
      have : 1 ≤ 2 * (far (coordinate c) y x / g) := by
        rw [← mul_div_assoc, le_div_iff₀ g0]
        linarith
      linarith
    have close (y) : |P y - (near ⁻¹' (A : Set (Types (LostLabels.renamings c)))).indicator 1 y| ≤ E * Q y := by
      refine le_trans ?_ (prodQ y)
      rw [← list_split (· ∈ A)]
      by_cases hy : near y ∈ A
      · rw [Set.indicator_of_mem (by simpa using hy), Pi.one_apply]
        refine (vP y).1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have a1 := list_mono (L := LA) (f := fun a => far (coordinate c) y a / g)
          (f' := fun a => 3 * (far (coordinate c) y a / g)) (fun a _ => ρ0 y a)
          fun a _ => by linarith [ρ0 y a]
        have a2 := list_mono (L := LB) (f := fun a => 1 + far (coordinate c) y a / g)
          (f' := fun a => 3 * (far (coordinate c) y a / g)) (fun a _ => by linarith [ρ0 y a])
          fun x hx => triple (near_le y x (Finset.mem_sdiff.mp ((mLB x).mp hx)).1)
            (sep _ hy x ((mLB x).mp hx))
        exact mul_le_mul a1.2 a2.2 a2.1 (a1.1.trans a1.2)
      · rw [Set.indicator_of_notMem (by simpa using hy), sub_zero]
        refine (vP y).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have a1 := list_mono (L := LB) (f := fun a => far (coordinate c) y a / g)
          (f' := fun a => 3 * (far (coordinate c) y a / g)) (fun a _ => ρ0 y a)
          fun a _ => by linarith [ρ0 y a]
        have a2 := list_mono (L := LA) (f := fun a => 1 + far (coordinate c) y a / g)
          (f' := fun a => 3 * (far (coordinate c) y a / g)) (fun a _ => by linarith [ρ0 y a])
          fun x hx => triple (near_le y x (hA ((mLA x).mp hx))) (by
            rw [far_comm]
            exact sep x ((mLA x).mp hx) _ (Finset.mem_sdiff.mpr ⟨near_mem y, hy⟩))
        exact mul_le_mul a2.2 a1.2 a1.1 (a2.1.trans a2.2)
    have Pμ : ∫ y, P y ∂μ = ∑ a ∈ A, μ.real {a} := by
      rw [LostPrinciple.integral_atoms hμ, ← Finset.sum_sdiff hA]
      have zero (M : List (Types (LostLabels.renamings c))) (x) (hx : x ∈ M) :
          (M.map fun a => far (coordinate c) x a / g).prod = 0 := by
        refine List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, ?_⟩)
        simp [far]
      rw [Finset.sum_eq_zero fun x hx => ?_, zero_add]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have := (vP x).1
        rw [zero _ x ((mLA x).mpr hx), zero_mul, mul_zero] at this
        rw [sub_eq_zero.mp (abs_nonpos_iff.mp this), mul_one]
      · have := (vP x).2
        rw [zero _ x ((mLB x).mpr hx), mul_zero, mul_zero] at this
        rw [abs_nonpos_iff.mp this, mul_zero]
    have Pν : |∫ y, P y ∂ν - ν.real (near ⁻¹' A)| ≤ E * (Cq*(C₀*ε)) := by
      have ind : Integrable ((near ⁻¹' (A : Set (Types (LostLabels.renamings c)))).indicator (1 : Types (LostLabels.renamings c) → ℝ)) ν :=
        (integrable_const (1:ℝ)).indicator (meas _)
      rw [← integral_indicator_one (meas _), ← integral_sub (LostPrinciple.integrable P ν) ind]
      refine (abs_integral_le_integral_abs).trans ?_
      calc _ ≤ ∫ y, E * Q y ∂ν := integral_mono ((LostPrinciple.integrable P ν).sub ind).abs
            ((LostPrinciple.integrable Q ν).const_mul _) close
        _ = E * ∫ y, Q y ∂ν := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left IQ (by positivity)
    have ΛP := tP (difference μ ν) (C₀*ε) fun w hw => words w (hw.trans (by omega))
    have five : 1 ≤ 5/g := by rw [le_div_iff₀ g0]; linarith
    have b2 : |∑ a ∈ A, (μ.real {a} - ν.real (near ⁻¹' {a}))| ≤ D/s^L * θ^L := by
      rw [Finset.sum_sub_distrib, cellsum, ← Pμ, θL]
      have e : ∫ y, P y ∂μ - ν.real (near ⁻¹' A) = difference μ ν P +
          (∫ y, P y ∂ν - ν.real (near ⁻¹' A)) := by
        change _ = (∫ y, P y ∂μ - ∫ y, P y ∂ν) + _
        ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add ΛP Pν).trans ?_)
      have p1 : (5/g)^(2*h-1) ≤ 5^(2*h)/g^(2*h) := by
        rw [← div_pow]
        exact pow_le_pow_right₀ five (by omega)
      have gs : g^(2*h) = s^L/((4*b)^b)^(2*h) := by
        rw [hg, div_pow, div_pow, hL, pow_mul s b (2*h)]
      calc _ ≤ 5^(2*h)/g^(2*h) * (C₀*ε) + E * (Cq*(C₀*ε)) :=
            add_le_add_left (mul_le_mul_of_nonneg_right p1 (mul_nonneg C0 εp.le)) _
        _ = _ := by
            simp only [E, D]
            rw [gs, div_div_eq_mul_div, div_div_eq_mul_div]
            exact collect _ _ _ _ _ _ _
    have b4 : s * (θ^L/s^L) ≤ θ := by
      rw [hl, pow_succ, pow_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ θ0.le lt.le l
      calc s * (θ^l * θ) = θ^l * (s*θ) := by ring
        _ ≤ s^l * (s*θ) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc _ ≤ s * (D/s^L * θ^L) := mul_le_mul_of_nonneg_left b2 s0
      _ = D * (s * (θ^L/s^L)) := by ring
      _ ≤ D * θ := mul_le_mul_of_nonneg_left b4 D0
      _ ≤ _ := by linarith
  obtain ⟨π, plan, cost⟩ := exists_plan typeDist_nonneg typeDist_self typeDist_comm
    typeDist_triangle S.card S rfl (fun x => μ.real {x}) (fun x => ν.real (near ⁻¹' {x})) _ M0
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    ((tot μ hμ).trans totν.symm) bal
  refine (wasserstein_near hμ near_mem meas hR plan).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_mul]
  refine add_le_add (cost.trans ?_) IR
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (K_mono cS) M0

end LostTypes
